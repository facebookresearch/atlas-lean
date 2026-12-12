/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic

namespace InformationTheory
open Finset

/-- **Triangle inconsistency exactly prices the best fit of pair scores.**
Let an antisymmetric table give the observed preference score for each ordered pair on a
finite alphabet. Sample all vertices independently from a positive law. The least mean
squared discrepancy from differences of scalar scores is one third of the mean squared
circulation on a random triangle. Row averages attain it, and every minimizer is the row
average plus a common constant. This includes skew log odds of pairwise choices.

Source: Y. Polyanskiy and Y. Wu, *Information Theory: From Coding to Learning*, author edition
of August 16, 2024, Exercise VI.3, p. 660 (least-squares regression with fixed design).
Proved here: the product-weight pair-score projection and triangle loss identity.
<https://people.lids.mit.edu/yp/homepage/data/itbook-export.pdf> -/
public theorem triangle_score_residual {I : Type*} [Fintype I] (p : I → ℝ) (L : I → I → ℝ)
    (hp : ∀ i, 0 < p i) (mass : ∑ i, p i = 1) (skew : ∀ i j, L i j = -L j i) :
    let E := fun (x : I → ℝ) => ∑ i,p i*x i
    let s := fun i => E (L i)
    let loss := fun v : I → ℝ => E fun i => E fun j => (L i j-(v i-v j))^2
    let curl := E fun i => E fun j => E fun k => (L i j+L j k+L k i)^2
    loss s=curl/3 ∧ ∀ v : I → ℝ,loss s≤loss v ∧
      (loss v=loss s ↔ ∀ i j,v i-s i=v j-s j) := by
  intro E s loss curl
  have add (f g : I → ℝ) : E (fun i => f i+g i)=E f+E g := by simp [E,mul_add,sum_add_distrib]
  have sub (f g : I → ℝ) : E (fun i => f i-g i)=E f-E g := by simp [E,mul_sub,sum_sub_distrib]
  have mul (a : ℝ) (f : I → ℝ) : E (fun i => a*f i)=a*E f := by
    dsimp only [E]; rw [mul_sum]; apply sum_congr rfl; intros; ring
  have const (a : ℝ) : E (fun _ => a)=a := by dsimp only [E]; rw [←sum_mul,mass,one_mul]
  have exch (f : I → I → ℝ) : (E fun i => E fun j => f i j)=(E fun j => E fun i => f i j) := by
    dsimp only [E]; simp_rw [mul_sum]; rw [sum_comm]; apply sum_congr rfl; intro j _
    apply sum_congr rfl; intros; ring
  have sc : E s=0 := by
    have eq : (E fun j => E fun i => L i j)=(E fun j => -1*s j) := by
      congr 1; funext j; dsimp only [s]; rw [←mul]; congr 1; funext i; linarith only [skew i j]
    have e := exch L; rw [eq,mul] at e; change E s= -1*E s at e; linarith
  let R := fun i j => L i j-(s i-s j)
  have row i : E (R i)=0 := by dsimp only [R]; rw [sub,sub,const,sc]; change s i-_=0; ring
  have col i : (E fun j => R j i)=0 := by
    have h : (fun j => R j i)=fun j => -1*R i j := by
      funext j; dsimp only [R]; linarith only [skew i j]
    rw [h,mul,row,mul_zero]
  let rhs := fun i j => (R i j)^2
  let T := fun (f : I → I → I → ℝ) => E fun i => E fun j => E fun k => f i j k
  have cyc f : T f=T (fun i j k => f k i j) := by
    dsimp only [T]; rw [exch (fun i j => E fun k => f i j k)]
    congr 1; funext j; exact exch (fun i k => f i j k)
  have diag : T (fun i j _ => rhs i j)=loss s := by dsimp only [T]; simp_rw [const]; rfl
  have cross : T (fun i j k => R i j*R j k)=0 := by
    dsimp only [T]; simp_rw [mul,row,mul_zero,const]
  have triple : curl=3*loss s := by
    have pt i j k : (L i j+L j k+L k i)^2=rhs i j+rhs k i+rhs j k+
        2*(R i j*R j k+R k i*R i j+R j k*R k i) := by dsimp only [rhs,R]; ring
    have d₂ := (cyc (fun i j _ => rhs i j)).symm.trans diag
    have c₂ := (cyc (fun i j k => R i j*R j k)).symm.trans cross
    have c₃ := (cyc (fun i j k => R k i*R i j)).symm.trans c₂
    dsimp only [T] at diag d₂ cross c₂ c₃
    simp only [const] at diag d₂
    dsimp only [curl]; simp only [pt,add,mul,diag,d₂,c₂,c₃,row,mul_zero,const]; ring
  refine ⟨by linarith only [triple],?_⟩; intro v
  let z := fun i => v i-s i
  have pt i j : (L i j-(v i-v j))^2=(R i j)^2+(z i-z j)^2-2*(z i*R i j-z j*R i j) := by
    dsimp only [z,R]; ring
  have r : (E fun i => E fun j => z j*R i j)=0 := by
    rw [exch (fun i j => z j*R i j)]; simp_rw [mul,col,mul_zero,const]
  have split : loss v=loss s+(E fun i => E fun j => (z i-z j)^2) := by
    dsimp only [loss]; simp only [pt,sub,add,mul,r,row,mul_zero,const,sub_self,sub_zero]; rfl
  have nn i : 0≤(E fun j => (z i-z j)^2) := sum_nonneg fun j _ => mul_nonneg (hp j).le (sq_nonneg _)
  have pos := sum_nonneg (s:=univ) fun i _ => mul_nonneg (hp i).le (nn i)
  refine ⟨by rw [split]; exact le_add_of_nonneg_right pos,?_⟩; rw [split,add_eq_left]
  constructor
  · intro h i j
    have rows := sum_eq_zero_iff_of_nonneg (s:=univ) (fun i _ => mul_nonneg (hp i).le (nn i))
    have outer := rows.mp h i (mem_univ _)
    have inner := (mul_eq_zero.mp outer).resolve_left (hp i).ne'
    have cells := sum_eq_zero_iff_of_nonneg (s:=univ)
      (fun j _ => mul_nonneg (hp j).le (sq_nonneg (z i-z j)))
    have ent := cells.mp inner j (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp ent).resolve_left (hp j).ne'))
  · intro h; have zero i j : (z i-z j)^2=0 := by rw [show z i=z j from h i j,sub_self]; norm_num
    simp_rw [zero,const]

end InformationTheory
