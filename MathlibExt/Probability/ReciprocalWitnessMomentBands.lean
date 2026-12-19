/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Finset.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic

/-!
# Quadratic moment certificates for reciprocal witness credits

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness pairs, pp. 29–30. Vadhan samples assignments through their witnessing
clauses. The two-moment bounds for inverse multiplicity and their exact equality cases are proved
here.
-/

@[expose] public section
namespace MathlibExt.Probability.ReciprocalWitnessMomentBands
open Finset

/-- **Quadratic credit matching a reciprocal at three positive witness counts.** The
constant, linear and quadratic terms are normalized by the product of the three nodes.
This polynomial can be averaged from the total mass and the first two raw moments.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness pairs, pp. 29–30. Vadhan represents assignments by occurrences at
satisfying clauses. This quadratic comparison for inverse multiplicities is defined here. -/
noncomputable def credit (a b c z : ℝ) := (z^2-(a+b+c)*z+a*b+b*c+c*a)/(a*b*c)

/-- **Moment certificates for the greatest or least reciprocal witness credit.**
On finitely many positive integer counts between two positive bounding counts, use either
endpoint and two adjacent positive integers as interpolation nodes. For any nonnegative
weights, the lower endpoint gives an upper expected credit and the upper endpoint gives a
lower one. Equality on either side requires every positive-weight count to be one of its
three interpolation nodes. Any other law on the same grid sharing the first two moments
and total mass has identical certificate values, so a touching law attains the extremum.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, assignment-witness pairs, pp. 29–30. Vadhan samples clause-assignment pairs. The discrete
reciprocal envelope and its equality and moment certificates are proved here. -/
theorem bands (S : Finset ℕ) (lo hi k : ℕ) (pl : 0 < lo) (pk : 0 < k)
    (range : ∀ z ∈ S, lo ≤ z ∧ z ≤ hi) (lh : lo ≤ hi) (w : ℕ → ℝ) (nn : ∀ z ∈ S, 0 ≤ w z) :
    let E := fun (v : ℕ → ℝ) (f : ℝ → ℝ) ↦ ∑ z ∈ S,v z*f z
    let Q := fun (a : ℕ) ↦ credit a k (k+1)
    E w (Q hi) ≤ E w (fun z ↦ (1:ℝ)/z) ∧ E w (fun z ↦ (1:ℝ)/z) ≤ E w (Q lo) ∧
      (∀ a ∈ ({lo,hi} : Finset ℕ),E w (Q a)=E w (fun z ↦ (1:ℝ)/z) ↔
        ∀ z ∈ S,0 < w z → z=a ∨ z=k ∨ z=k+1) ∧
      ∀ v : ℕ → ℝ,E v (fun _ ↦ 1)=E w (fun _ ↦ 1) → E v id=E w id →
        E v (·^2)=E w (·^2) → ∀ a,E v (Q a)=E w (Q a) := by
  intro E Q
  have pk' : (0:ℝ) < k := by exact_mod_cast pk
  have ident (a z : ℕ) (pa : 0 < a) (pz : 0 < z) :
      (Q a z-(1:ℝ)/z)*((a:ℝ)*k*(k+1)*z)=((z:ℝ)-a)*(z-k)*(z-(k+1)) := by
    dsimp [Q,credit]; field_simp; ring
  have adj (z : ℕ) : 0 ≤ ((z:ℝ)-k)*(z-(k+1)) := by
    by_cases h : z ≤ k
    · have u : (z:ℝ) ≤ k := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · have u : (k:ℝ)+1 ≤ z := by exact_mod_cast (by omega : k+1 ≤ z)
      exact mul_nonneg (by linarith) (by linarith)
  have bound z (hz : z∈S) : Q hi z ≤ (1:ℝ)/z ∧ (1:ℝ)/z ≤ Q lo z := by
    have ⟨low,top⟩ := range z hz; have pz := pl.trans_le low; have ph := pl.trans_le lh
    have L := ident lo z pl pz; have H := ident hi z ph pz
    have bz : (0:ℝ)<z := by exact_mod_cast pz
    have bl : (0:ℝ)<lo := by exact_mod_cast pl
    have bh : (0:ℝ)<hi := by exact_mod_cast ph
    constructor
    · apply sub_nonpos.mp; apply nonpos_of_mul_nonpos_left _ (show (0:ℝ)<hi*k*(k+1)*z by positivity)
      rw [H,mul_assoc]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr (by exact_mod_cast top)) (adj z)
    · apply sub_nonneg.mp; apply nonneg_of_mul_nonneg_left _ (show (0:ℝ)<lo*k*(k+1)*z by positivity)
      rw [L,mul_assoc]
      exact mul_nonneg (sub_nonneg.mpr (by exact_mod_cast low)) (adj z)
  have equal (a z : ℕ) (pa : 0 < a) (pz : 0 < z) : Q a z=(1:ℝ)/z ↔ z=a ∨ z=k ∨ z=k+1 := by
    have t := ident a z pa pz
    have den : (a:ℝ)*k*(k+1)*z≠0 := by positivity
    rw [← sub_eq_zero,← mul_eq_zero_iff_right den,t]; simp only [mul_eq_zero,sub_eq_zero]
    norm_cast; tauto
  refine ⟨sum_le_sum (fun z hz ↦ mul_le_mul_of_nonneg_left (bound z hz).1 (nn z hz)),
    sum_le_sum (fun z hz ↦ mul_le_mul_of_nonneg_left (bound z hz).2 (nn z hz)),?_,?_⟩
  · intro a ha; simp only [mem_insert,mem_singleton] at ha; constructor
    · intro eq z hz pw
      have signCase (u v : ℝ → ℝ) (order : ∀ j ∈ S,u j ≤ v j) (same : E w u=E w v) : u z=v z := by
        have zero : ∑ j ∈ S,(w j*v j-w j*u j)=0 := by
          rw [sum_sub_distrib]; exact sub_eq_zero.mpr same.symm
        have t := (sum_eq_zero_iff_of_nonneg (fun j hj ↦ sub_nonneg.mpr
          (mul_le_mul_of_nonneg_left (order j hj) (nn j hj)))).mp zero z hz
        exact mul_left_cancel₀ pw.ne' (sub_eq_zero.mp t).symm
      apply (equal a z (by rcases ha with rfl|rfl <;> omega) (pl.trans_le (range z hz).1)).mp
      rcases ha with rfl|rfl
      · exact (signCase _ _ (fun j hj ↦ (bound j hj).2) eq.symm).symm
      · exact signCase _ _ (fun j hj ↦ (bound j hj).1) eq
    · intro touch; apply sum_congr rfl; intro z hz; by_cases pw : w z=0; · simp [pw]
      rw [(equal a z (by rcases ha with rfl|rfl <;> omega) (pl.trans_le (range z hz).1)).mpr
        (touch z hz (lt_of_le_of_ne (nn z hz) (Ne.symm pw)))]
  · intro v h₀ h₁ h₂ a
    have form (u : ℕ → ℝ) : E u (Q a)=(E u (·^2)-(a+k+(k+1):ℝ)*E u id+
        (a*k+k*(k+1)+(k+1)*a:ℝ)*E u (fun _ ↦ 1))/(a*k*(k+1):ℝ) := by
      dsimp only [E,Q,credit,id_eq]; simp_rw [Finset.mul_sum]
      rw [← sum_sub_distrib,← sum_add_distrib,Finset.sum_div]
      apply sum_congr rfl; intro z _; ring
    rw [form,form,h₀,h₁,h₂]

end MathlibExt.Probability.ReciprocalWitnessMomentBands
