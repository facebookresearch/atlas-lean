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

/-!
# Acceptance using only the witness multiplicity class

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witness pairs for approximate union counting, pp. 29–30. Vadhan samples assignment-clause
witnesses and keeps canonical representatives. The unequal witness weights and bounded-distortion
retention optimum are proved here.
-/

@[expose] public section
namespace MathlibExt.Probability.CountOnlyWitnessRetention
open Finset

/-- **Pointwise greatest class acceptance for a prescribed spread budget.**
Here $m$ is the globally smallest proposal density and $u$ the largest density within the
observed witness-count class. Accept all proposals unless that would exceed the common cap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witness pairs for approximate union counting, pp. 29–30. Vadhan samples labeled
assignment witnesses. The distortion-limited acceptance profile is defined here. -/
noncomputable def clip (R m u : ℝ) := min 1 (R*m/u)

/-- **Witness counts suffice exactly down to the worst within-class spread.**
For positive proposal densities let each class have attained positive extremes and let the
global minimum be attained. A count-only rule accepts with positive probability at most one.
Require every accepted density to be at most a prescribed positive factor times any other.
This is feasible precisely when that factor covers every class spread. The clipped rule
then dominates every feasible acceptance coordinatewise and maximizes total retained mass
against any nonnegative weighting of the input population.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§2.3.3, witness pairs for approximate union counting, pp. 29–30. Vadhan uses assignment
multiplicity in sampling a union. The limited-information distortion threshold and pointwise
greatest rule are proved here. -/
theorem greatest {I K : Type*} [Fintype I] (cls : I → K) (w : I → ℝ) (L U : K → ℝ)
    (m R : ℝ) (pm : 0 < m) (pr : 0 < R) (minim : ∀ k, m ≤ L k) (bot : ∃ k, L k = m)
    (bounds : ∀ i, L (cls i) ≤ w i ∧ w i ≤ U (cls i))
    (ends : ∀ k, (∃ i, cls i = k ∧ w i = L k) ∧ ∃ j, cls j = k ∧ w j = U k) :
    let ok := fun (a : K → ℝ) ↦ (∀ k,0 < a k ∧ a k ≤ 1) ∧
      ∀ i j,w i*a (cls i) ≤ R*(w j*a (cls j))
    let best := fun k ↦ clip R m (U k)
    ((∃ a,ok a) ↔ ∀ k,U k ≤ R*L k) ∧
      ((∀ k,U k ≤ R*L k) → ok best ∧ (∀ a,ok a → ∀ k,a k ≤ best k) ∧
        ∀ a,ok a → ∀ mass : I → ℝ,(∀ i,0 ≤ mass i) →
          (∑ i,mass i*w i*a (cls i)) ≤ ∑ i,mass i*w i*best (cls i)) := by
  intro ok best
  have lu k : L k ≤ U k := by
    obtain ⟨i,ik,wi⟩ := (ends k).1; simpa only [ik,wi] using (bounds i).2
  have pl k : 0 < L k := lt_of_lt_of_le pm (minim k)
  have pu k : 0 < U k := lt_of_lt_of_le (pl k) (lu k)
  have pw i : 0 < w i := lt_of_lt_of_le (pl _) (bounds i).1
  have valid (spread : ∀ k,U k ≤ R*L k) : ok best := by
    have prm := mul_pos pr pm
    have br k : 0 < best k ∧ best k ≤ 1 := ⟨lt_min zero_lt_one (div_pos prm (pu k)),min_le_left ..⟩
    refine ⟨br,?_⟩; intro i j
    have high : w i*best (cls i) ≤ R*m := by
      calc _ ≤ U (cls i)*best (cls i) := mul_le_mul_of_nonneg_right (bounds i).2 (br _).1.le
           _ ≤ R*m := by
             have b := (le_div_iff₀ (pu (cls i))).mp (min_le_right 1 (R*m/U (cls i)))
             change U (cls i)*min 1 (R*m/U (cls i)) ≤ R*m
             rw [mul_comm]; exact b
    have low : m ≤ w j*best (cls j) := by
      apply le_trans _ (mul_le_mul_of_nonneg_right (bounds j).1 (br _).1.le)
      dsimp only [best,clip]; rw [mul_min_of_nonneg _ _ (pl _).le]; apply le_min
      · simpa using minim (cls j)
      · rw [← mul_div_assoc]; apply (le_div_iff₀ (pu _)).mpr
        have h := mul_le_mul_of_nonneg_left (spread (cls j)) pm.le; linarith only [h]
    exact high.trans (mul_le_mul_of_nonneg_left low pr.le)
  have dominates (a : K → ℝ) (ha : ok a) k : a k ≤ best k := by
    obtain ⟨z,lz⟩ := bot; obtain ⟨j,jz,wj⟩ := (ends z).1; obtain ⟨i,ik,wi⟩ := (ends k).2
    have h := ha.2 i j; rw [wi,ik,wj,jz,lz] at h
    have b := mul_le_mul_of_nonneg_left (ha.1 z).2 pm.le
    apply le_min (ha.1 k).2; apply (le_div_iff₀ (pu k)).mpr
    calc a k*U k = U k*a k := mul_comm ..
         _ ≤ R*(m*a z) := h
         _ ≤ R*m := by apply mul_le_mul_of_nonneg_left _ pr.le; linarith only [b]
  refine ⟨⟨?_,fun sp ↦ ⟨best,valid sp⟩⟩,?_⟩
  · rintro ⟨a,ha⟩ k; obtain ⟨j,jk,wj⟩ := (ends k).1; obtain ⟨i,ik,wi⟩ := (ends k).2
    have h := ha.2 i j; rw [wi,ik,wj,jk,mul_left_comm] at h
    apply (le_of_mul_le_mul_right _ (ha.1 k).1); linarith only [h]
  · intro sp; refine ⟨valid sp,dominates,?_⟩; intro a ha mass nn
    apply sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_left (dominates a ha _) (mul_nonneg (nn i) (pw i).le)

end MathlibExt.Probability.CountOnlyWitnessRetention
