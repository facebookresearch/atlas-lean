/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.LinearAlgebra.Vandermonde
public import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic

@[expose] public section
namespace MathlibExt.Probability
open Finset Real
open scoped BigOperators

private theorem gridInj {m : ℕ} (u : Fin m → ℝ) (sep : Function.Injective u)
    (o h v : ℝ) (step : h ≠ 0) (var : 0 < v) (p q : Fin m → ℝ) :
    let L := fun (w : Fin m → ℝ) y => ∑ j,w j*exp (-(y-u j)^2/(2*v))
    (∀ i : Fin m, L p (o+h*i.val)=L q (o+h*i.val)) ↔ p=q := by
  classical
  intro L
  let z := fun j => exp (h*u j/v)
  let a := fun j => exp ((2*o*u j-u j^2)/(2*v))
  have distinct : Function.Injective z := by
    intro j k eq; apply sep; have e := exp_injective eq
    exact mul_left_cancel₀ step ((div_left_inj₀ var.ne').mp e)
  have eval (w : Fin m → ℝ) (i : Fin m) : L w (o+h*i.val)=
      exp (-(o+h*i.val)^2/(2*v))*(∑ j,(w j*a j)*z j^i.val) := by
    dsimp only [L]; rw [mul_sum]; apply sum_congr rfl; intro j _
    dsimp only [z,a]; rw [←exp_nat_mul]
    have arg : -((o+h*(i.val:ℝ)-u j)^2)/(2*v)=
        (-(o+h*i.val)^2/(2*v)+(2*o*u j-u j^2)/(2*v))+i.val*(h*u j/v) := by ring
    rw [arg,exp_add,exp_add]; ring
  constructor
  · intro data
    let b := fun j => (p j-q j)*a j
    have zero := Matrix.eq_zero_of_forall_pow_sum_mul_pow_eq_zero (v := b) distinct (fun i => by
      have e := data i; rw [eval,eval] at e; have c := mul_left_cancel₀ (exp_pos _).ne' e
      dsimp only [b]; simp_rw [sub_mul,sum_sub_distrib]; exact sub_eq_zero.mpr c)
    funext j; have e : (p j-q j)*a j=0 := congrFun zero j
    exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_right (exp_pos _).ne')
  · rintro rfl i; rfl

/-- **An arithmetic grid distinguishes finite mixtures of equal-variance Gaussian translates.**
Given $m$ distinct real centers, any $m$ consecutive samples on an arithmetic grid of nonzero
step determine every weight of their Gaussian kernels with common variance $v>0$. The weights
may be signed or zero. In particular two mixtures with at most $k$ centers each can be compared
on the union of their centers, so $2k$ grid samples suffice without knowing the centers first.

Source: R. O'Donnell, [*Analysis of Boolean Functions*](https://arxiv.org/pdf/2105.10386v1),
May 2021 arXiv edition, Notation 11.1, p. 328, gives the standard Gaussian density.
Identification of two finite equal-variance location mixtures from an arithmetic grid, with no
more samples than the number of distinct candidate centers in their union, is proved here. -/
theorem gaussian_mixture_grid_identification {m : ℕ} (u : Fin m → ℝ) (sep : Function.Injective u)
    (o h v : ℝ) (step : h ≠ 0) (var : 0 < v) (p q : Fin m → ℝ) :
    let L := fun (w : Fin m → ℝ) y => ∑ j,w j*exp (-(y-u j)^2/(2*v))
    let M := fun (S : Finset ℝ) (w : ℝ → ℝ) y => ∑ z∈S,w z*exp (-(y-z)^2/(2*v))
    ((∀ i : Fin m, L p (o+h*i.val)=L q (o+h*i.val)) ↔ p=q) ∧
      ∀ (A B : Finset ℝ) (w t : ℝ → ℝ) (k : ℕ),A.card≤k → B.card≤k →
        (∀ j : ℕ,j<2*k → M A w (o+h*j)=M B t (o+h*j)) →
        ∀ z,(if z∈A then w z else 0)=(if z∈B then t z else 0) := by
  classical
  intro L M; refine ⟨gridInj u sep o h v step var p q,?_⟩; intro A B w t k a b eq
  let U := A∪B
  let e : Fin U.card ≃ ↥U := (Fintype.equivFinOfCardEq (Fintype.card_coe U)).symm
  let z := fun i => (e i).val
  let wp := fun y => if y∈A then w y else 0
  let tp := fun y => if y∈B then t y else 0
  have small : U.card≤2*k := (card_union_le A B).trans (by omega)
  have extend (S : Finset ℝ) (sub : S⊆U) (f : ℝ → ℝ) y :
      (∑ i,(if z i∈S then f (z i) else 0)*exp (-(y-z i)^2/(2*v)))=M S f y := by
    rw [e.sum_comp (fun j : U => (if j.val∈S then f j.val else 0)*exp (-(y-j.val)^2/(2*v)))]
    rw [sum_coe_sort U (fun y' => (if y'∈S then f y' else 0)*exp (-(y-y')^2/(2*v)))]
    simp_rw [ite_mul,zero_mul]; rw [←sum_filter]; dsimp only [M]
    have same : U.filter (fun t => t∈S)=S := by
      ext t; simp only [mem_filter,and_iff_right_iff_imp]; exact fun h => sub h
    rw [same]
  have equal := (gridInj z (Subtype.val_injective.comp e.injective) o h v step var
    (wp ∘ z) (tp ∘ z)).mp (fun i => by
      simpa only [Function.comp_apply,wp,tp,extend A subset_union_left,extend B subset_union_right]
        using eq i.val (i.isLt.trans_le small))
  intro y; by_cases mem : y∈U
  · obtain ⟨i,hi⟩ := e.surjective ⟨y,mem⟩; have zz : z i=y := congrArg Subtype.val hi
    simpa only [Function.comp_apply,zz,wp,tp] using congrFun equal i
  · have na : y∉A := fun h => mem (mem_union_left _ h)
    have nb : y∉B := fun h => mem (mem_union_right _ h)
    simp [na,nb]

end MathlibExt.Probability
