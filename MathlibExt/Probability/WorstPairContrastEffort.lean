/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic

/-!
# Simultaneous precision for pairwise oracle contrasts

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates a single oracle average. Here an
observer chooses which two independent stratum means to contrast after the effort has been
allocated.
-/

@[expose] public section
namespace MathlibExt.Probability.WorstPairContrastEffort
open Finset

/-- **Variance bill for contrasting two different independent stratum means.**
At stratum $i$, dividing the positive variance load by its positive effort
fraction gives the variance of its estimate. For independent estimates the
variances add when one is subtracted from the other.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan samples an oracle average. Here the observer
can name two different strata after the sampling budget has been committed. -/
noncomputable def bill {I : Type*} (v x : I → ℝ) (i j : I) := v i / x i + v j / x j

private theorem half {I : Type*} [Fintype I] (w z : I → ℝ) (m : ℝ)
    (pw : ∀ i, 0 ≤ w i ∧ 2 * w i ≤ 1) (unit : ∑ i, w i = 1)
    (bound : ∀ i j, i ≠ j → z i + z j ≤ 2 * m) : ∑ i, w i * z i ≤ m := by
  classical
  by_cases all : ∀ i,z i≤m
  · have h := sum_le_sum (s:=univ) fun i _ ↦ mul_le_mul_of_nonneg_left (all i) (pw i).1
    rw [←sum_mul,unit,one_mul] at h; exact h
  push Not at all; obtain ⟨o,ho⟩ := all
  let S := (univ : Finset I).erase o
  have cap i (hi : i∈S) : z i≤2*m-z o := by
    have e := bound i o (ne_of_mem_erase hi); linarith only [e]
  have h := sum_le_sum (s:=S) fun i hi ↦ mul_le_mul_of_nonneg_left (cap i hi) (pw i).1
  rw [←sum_mul] at h
  have one : (∑ i∈S,w i)+w o=1 := (sum_erase_add univ w (mem_univ o)).trans unit
  have tot : (∑ i∈S,w i*z i)+w o*z o=∑ i,w i*z i :=
    sum_erase_add univ (fun i ↦ w i*z i) (mem_univ o)
  have e : (∑ i∈S,w i)=1-w o := by linarith only [one]
  rw [e] at h
  nlinarith only [tot,h,mul_nonneg (sub_nonneg.mpr (pw o).2) (sub_nonneg.mpr ho.le)]

private theorem certify {I : Type*} [Fintype I] (v w q x : I → ℝ) (m : ℝ)
    (pm : 0 < m) (pw : ∀ i, 0 ≤ w i ∧ 2 * w i ≤ 1) (px : ∀ i, 0 < x i)
    (uw : ∑ i, w i = 1) (uq : ∑ i, q i = 1) (ux : ∑ i, x i = 1)
    (factor : ∀ i, w i * v i = m * (q i) ^ 2)
    (safe : ∀ i j, i ≠ j → bill v x i j ≤ 2 * m) : x = q := by
  have h := half w (fun i ↦ v i/x i) m pw uw safe
  have cost i : w i*(v i/x i)=m*((q i)^2/x i) := by rw [←mul_div_assoc,factor,mul_div_assoc]
  simp_rw [cost] at h; rw [←mul_sum] at h
  have limit : (∑ i,(q i)^2/x i)≤1 := by nlinarith only [h,pm]
  have ident i : (q i-x i)^2/x i=(q i)^2/x i-2*q i+x i := by field_simp [(px i).ne']; ring
  have p i : 0≤(q i-x i)^2/x i := div_nonneg (sq_nonneg _) (px i).le
  have eq : (∑ i,(q i-x i)^2/x i)=0 := by
    apply le_antisymm _ (sum_nonneg fun i _ ↦ p i); simp_rw [ident]
    rw [sum_add_distrib,sum_sub_distrib,←mul_sum,uq,ux]; linarith only [limit]
  funext i; have each := (sum_eq_zero_iff_of_nonneg (fun i _ ↦ p i)).mp eq i (mem_univ _)
  have zero := (div_eq_zero_iff.mp each).resolve_right (px i).ne'
  nlinarith only [zero,sq_nonneg (q i-x i)]

/-- **The half-load threshold separates proportional effort from a single dominant stratum.**
On a finite roster of at least two distinct strata, all variance loads are
positive. Name a heaviest stratum and another distinct one. Effort fractions
must be positive and sum to one. If the heaviest load is no larger than the
rest combined, only effort proportional to load protects every pair at twice
total load. Otherwise split effort between the heaviest and the rest in
proportion to the square roots of their loads, then split the rest by load.
Only that rule meets its squared sum-of-roots bill. Both stated budgets are
attained by a pair, including at the boundary between the regimes.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.1, Computational Problem 2.23, p. 24. Vadhan estimates an oracle mean. Here a fixed design
must estimate any contrast between two independent stratum means. -/
theorem optimum {I : Type*} [Fintype I] [DecidableEq I] (o k : I) (ok : o ≠ k)
    (v : I → ℝ) (pv : ∀ i, 0 < v i) (largest : ∀ i, v i ≤ v o) :
    let H := ∑ i∈univ.erase o,v i; let V := v o+H
    let a := Real.sqrt (v o); let b := Real.sqrt H
    let solve := fun (q : I → ℝ) R ↦ (∀ i,0<q i) ∧ (∑ i,q i)=1 ∧ bill v q o k=R ∧
      ∀ x : I → ℝ,(∀ i,0<x i) → (∑ i,x i)=1 → ((∀ i j,i≠j → bill v x i j≤R) ↔ x=q)
    (v o≤H → solve (fun i ↦ v i/V) (2*V)) ∧
      (H≤v o → solve (fun i ↦ if i=o then a/(a+b) else v i/(b*(a+b))) ((a+b)^2)) := by
  intro H V a b solve
  let S := (univ : Finset I).erase o
  have inc i (ne : i ≠ o) : v i≤H :=
    single_le_sum (fun j _ ↦ (pv j).le) (mem_erase.mpr ⟨ne,mem_univ _⟩)
  have ph := lt_of_lt_of_le (pv k) (inc k (Ne.symm ok)); have pV : 0<V := add_pos (pv o) ph
  have total : (∑ i,v i)=V := by dsimp [V,H]; rw [←sum_erase_add univ v (mem_univ o)]; ring
  constructor
  · intro bal; let q := fun i ↦ v i/V
    have pq i : 0<q i := div_pos (pv i) pV
    have unit : (∑ i,q i)=1 := by dsimp [q]; rw [←sum_div,total,div_self pV.ne']
    have pw i : 0≤q i ∧ 2*q i≤1 := by
      refine ⟨(pq i).le,?_⟩
      dsimp [q]; rw [←mul_div_assoc,div_le_one pV]; dsimp [V]; linarith [largest i]
    have each i : v i/q i=V := by dsimp [q]; field_simp [(pv i).ne',pV.ne']
    refine ⟨pq,unit,by change v o/q o+v k/q k=2*V; rw [each,each]; ring,?_⟩
    intro x px ux; constructor
    · apply certify v q q x V pV pw px unit unit ux
      intro i; dsimp [q]; field_simp [pV.ne']
    · rintro rfl i j _; change v i/q i+v j/q j≤2*V; rw [each,each]; linarith
  · intro dom
    have pa : 0<a := Real.sqrt_pos.mpr (pv o); have pb : 0<b := Real.sqrt_pos.mpr ph
    have aa : a^2=v o := Real.sq_sqrt (pv o).le; have bb : b^2=H := Real.sq_sqrt ph.le
    have ab : b≤a := Real.sqrt_le_sqrt dom; have ps := add_pos pa pb
    let q := fun i ↦ if i=o then a/(a+b) else v i/(b*(a+b))
    let w := fun i ↦ if i=o then (1/2:ℝ) else v i/(2*H)
    have splitSum (f : I → ℝ) : (∑ i,f i)=(∑ i∈S,f i)+f o := (sum_erase_add _ _ (mem_univ o)).symm
    have bulk t : (∑ i∈S,v i/t)=H/t := (sum_div S v t).symm
    have unit : (∑ i,q i)=1 := by
      rw [splitSum]; dsimp only [q]; simp only [ite_true]
      rw [sum_congr rfl (fun i hi ↦ ite_eq_right (ne_of_mem_erase hi)),bulk,←bb]; field_simp; ring
    have uw : (∑ i,w i)=1 := by
      rw [splitSum]; dsimp only [w]; simp only [ite_true]
      rw [sum_congr rfl (fun i hi ↦ ite_eq_right (ne_of_mem_erase hi)),bulk]; field_simp; ring
    have pq i : 0<q i := by
      dsimp only [q]; split
      · exact div_pos pa ps
      · exact div_pos (pv i) (mul_pos pb ps)
    have pw i : 0≤w i ∧ 2*w i≤1 := by
      dsimp [w]; split_ifs with e
      · norm_num
      · refine ⟨div_nonneg (pv i).le (by positivity),?_⟩
        rw [←mul_div_assoc,div_le_one (by positivity)]; linarith only [inc i e]
    have each i : v i/q i=if i=o then a*(a+b) else b*(a+b) := by
      dsimp only [q]; split_ifs with e
      · rw [e,←aa]; field_simp
      · field_simp [(pv i).ne']
    have bk : bill v q o k=(a+b)^2 := by dsimp only [bill]; rw [each,each]; simp [Ne.symm ok]; ring
    refine ⟨pq,unit,bk,?_⟩; intro x px ux; constructor
    · intro safe; apply certify v w q x ((a+b)^2/2) (by positivity) pw px uw unit ux
      · intro i; dsimp only [w,q]; split_ifs with e
        · rw [e,←aa]; field_simp
        · rw [←bb]; field_simp
      · intro i j ne; linarith only [safe i j ne]
    · rintro rfl i j ne; dsimp only [bill]; rw [each,each]; split_ifs <;> grind

end MathlibExt.Probability.WorstPairContrastEffort
