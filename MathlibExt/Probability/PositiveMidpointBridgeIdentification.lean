/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.Finset.Max
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

/-!
# Identification by two-step midpoint bridges

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes finite walk
transition matrices. The inverse result from midpoint laws of positive kernels is proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.PositiveMidpointBridgeIdentification
open Finset
variable {I : Type*} [Fintype I]

/-- **Conditional midpoint of a two-step walk.** Fix the starting and ending states.
Normalize the product of the two edge weights over all possible intermediate states.
Strict positivity makes this a distribution without any endpoint support restrictions.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan studies powers of finite
walk transition matrices. This observation records the conditional middle state. -/
noncomputable def bridge (P : I → I → ℝ) (i j k : I) :=
  P i k * P k j / ∑ l, P i l * P l j

/-- **Identification by normalized two-step bridge data.** For positive tables on a
nonempty finite space, identical midpoint laws are equivalent to a common scalar times
a positive potential ratio on every edge. If both tables are stochastic, identical
midpoint laws force equality of all transitions. The conclusion does not assume a known
stationary distribution, symmetry, or that a transition operator is invertible.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.4.2, finite walk transition matrices and powers, pp. 35–37. Vadhan describes transition
matrices for finite walks. The multiplicative ambiguity and its elimination by row normalization
are proved here. -/
theorem identify (o : I) (P Q : I → I → ℝ) (pp : ∀ i j, 0 < P i j) (pq : ∀ i j, 0 < Q i j) :
    let same := ∀ i j k,bridge P i j k=bridge Q i j k
    (same ↔ ∃ t : ℝ,0<t ∧ ∃ h : I → ℝ,(∀ i,0<h i) ∧ ∀ i j,Q i j=t*P i j*h j/h i) ∧
      ((∀ i,(∑ j,P i j)=1) → (∀ i,(∑ j,Q i j)=1) → (same ↔ P=Q)) := by
  classical
  intro same
  let D := fun (A : I → I → ℝ) i j ↦ ∑ k,A i k*A k j
  have dp (A : I → I → ℝ) (pos : ∀ i j,0<A i j) i j : 0<D A i j :=
    sum_pos (fun k _ ↦ mul_pos (pos ..) (pos ..)) ⟨o,mem_univ _⟩
  have gauge : same ↔ ∃ t : ℝ,0<t ∧ ∃ h : I → ℝ,(∀ i,0<h i) ∧ ∀ i j,Q i j=t*P i j*h j/h i := by
    constructor
    · intro eq; let h := fun j ↦ Q o j/P o j
      refine ⟨h o,div_pos (pq ..) (pp ..),h,fun j ↦ div_pos (pq ..) (pp ..),?_⟩
      intro i j; have scale k : Q o k*Q k j=(P o k*P k j)*(D Q o j/D P o j) := by
        have e := eq o j k; change _/D P o j=_/D Q o j at e
        field_simp [(dp P pp o j).ne',(dp Q pq o j).ne'] at e ⊢; linarith
      have a := scale i; have b := scale o
      dsimp [h]; field_simp [(pp o i).ne',(pp o j).ne',(pp o o).ne',(pq o i).ne']
      linear_combination P o o * P o j * a - P o i * P i j * b
    · rintro ⟨t,pt,h,ph,g⟩ i j k
      have term l : Q i l*Q l j=(t^2*h j/h i)*(P i l*P l j) := by
        rw [g i l,g l j]; field_simp [(ph i).ne',(ph l).ne']
      change _/D P i j=_/D Q i j
      have den : D Q i j=(t^2*h j/h i)*D P i j := by dsimp [D]; simp_rw [term,← mul_sum]
      rw [den,term]; field_simp [(dp P pp i j).ne',pt.ne',(ph i).ne',(ph j).ne']
  refine ⟨gauge,?_⟩; intro rp rq; constructor
  · intro eq; obtain ⟨t,tp,h,hp,g⟩ := gauge.mp eq
    have avg i : t*(∑ j,P i j*h j)=h i := by
      have z := rq i; simp_rw [g i,← sum_div,mul_assoc,← mul_sum] at z
      exact (div_eq_one_iff_eq (hp i).ne').mp z
    obtain ⟨a,_,lo⟩ := exists_min_image univ h ⟨o,mem_univ _⟩
    obtain ⟨b,_,hi⟩ := exists_max_image univ h ⟨o,mem_univ _⟩
    have bounds i : h a≤∑ j,P i j*h j ∧ (∑ j,P i j*h j)≤h b := by
      have lower := sum_le_sum (s := univ)
        (fun j _ ↦ mul_le_mul_of_nonneg_left (lo j (mem_univ _)) (pp i j).le)
      have upper := sum_le_sum (s := univ)
        (fun j _ ↦ mul_le_mul_of_nonneg_left (hi j (mem_univ _)) (pp i j).le)
      rw [← sum_mul,rp,one_mul] at lower upper; exact ⟨lower,upper⟩
    have one : t=1 := by
      have l := mul_le_mul_of_nonneg_left (bounds a).1 tp.le
      have u := mul_le_mul_of_nonneg_left (bounds b).2 tp.le
      rw [avg] at l u; rcases lt_trichotomy t 1 with z|z|z
      · nlinarith [mul_pos (sub_pos.mpr z) (hp b)]
      · exact z
      · nlinarith [mul_pos (sub_pos.mpr z) (hp a)]
    have z : (∑ j,P a j*(h j-h a))=0 := by
      simp_rw [mul_sub,sum_sub_distrib,← sum_mul,rp,one_mul]
      have e := avg a; rw [one,one_mul] at e; linarith
    have flat j : h j=h a := by
      have ge j : 0 ≤ P a j * (h j-h a) :=
        mul_nonneg (pp a j).le (sub_nonneg.mpr (lo j (mem_univ _)))
      have e := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ ge j)).mp z j (mem_univ _)
      exact sub_eq_zero.mp ((mul_eq_zero.mp e).resolve_left (pp a j).ne')
    funext i j; rw [g i j,one,one_mul,flat i,flat j,mul_div_cancel_right₀ _ (hp a).ne']
  · rintro rfl; intro i j k; rfl

end MathlibExt.Probability.PositiveMidpointBridgeIdentification
