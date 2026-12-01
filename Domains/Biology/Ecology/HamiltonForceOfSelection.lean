/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Ecology.HamiltonFecunditySensitivity

/-!
# Hamilton's force of selection on survival

In a finite life table through age `N`, with positive survival factors at all ages,
nonnegative fecundity at all ages, and positive fecundity at some age in `1, …, N`,
let `r` solve the discrete Euler–Lotka equation. The survival indicator is the inverse
generation time before reproduction, never increases with age, and strictly decreases
from `a` to `a + 1` when `a + 1 ≤ N` and fecundity at `a + 1` is positive. The proof
splits the discounted fecundity tail at its first term.

## References

* W. D. Hamilton, *The moulding of senescence by natural selection*, Journal of Theoretical
  Biology 12 (1966), 12–45, Eq. (8). https://doi.org/10.1016/0022-5193(66)90184-6
* Annette Baudisch, *Hamilton's indicators of the force of selection*, Proceedings of the
  National Academy of Sciences 102 (2005), 8263–8268, Eq. (4a).
  https://doi.org/10.1073/pnas.0502155102
* James Holland Jones, *Notes on Hamilton (1966)*, Stanford lecture notes, p. 1.
  https://github.com/eehh-stanford/life_history_in_ten_papers/blob/master/Jones-Hamilton1966-notes.pdf
-/

@[expose] public section

namespace Domains.Biology.Ecology.HamiltonForceOfSelection

open Finset Real
open Domains.Biology.Ecology.HamiltonFecunditySensitivity

/-- **Hamilton's survival indicator** at age `a`: `(∑_{x=a+1}^N e^{-rx} l_x m_x) / T`. -/
noncomputable def survivalIndicator (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) (a : ℕ) : ℝ :=
  (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x) / generationTime N p m r

/-- **One-step decomposition of the survival indicator.** At age `a`, if `a + 1 ≤ N`,
add the normalized discounted fecundity at age `a + 1` to the indicator at that age.
If `a + 1 > N`, the tail is empty and the indicator is zero. -/
theorem survivalIndicator_eq_ite (N : ℕ) (p m : ℕ → ℝ) (r : ℝ) (a : ℕ) :
    survivalIndicator N p m r a = if a + 1 ≤ N then
      survivalIndicator N p m r (a + 1) +
        exp (-(r * (a + 1 : ℕ))) * survivorship p (a + 1) * m (a + 1) /
          generationTime N p m r else 0 := by
  split
  · rename_i ha
    have hI : Icc (a + 1) N = insert (a + 1) (Icc (a + 1 + 1) N) := by
      ext x
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : a + 1 ∉ Icc (a + 1 + 1) N := by simp
    simp only [survivalIndicator, hI, sum_insert hnot, add_div]
    rw [add_comm]
  · rename_i ha
    have hI : Icc (a + 1) N = ∅ := Icc_eq_empty ha
    simp [survivalIndicator, hI]

/-- **The force of selection on survival declines with age** (Hamilton 1966). With `p_a > 0` for
all `a`, `m_x ≥ 0` for all `x`, some `m_x > 0` with `1 ≤ x ≤ N`, and `r` solving the discrete
Euler–Lotka equation `lotkaSum N p m r = 1`: the survival indicator equals `1/T` at every age
`a` with no reproduction at ages `1, …, a`; it never increases from `a` to `a + 1`; and it
strictly decreases from `a` to `a + 1` whenever `a + 1 ≤ N` and `m_{a+1} > 0`.

Sources: Hamilton (1966); Jones, "Notes on Hamilton (1966)". -/
theorem survivalIndicator_antitone (N : ℕ) (p m : ℕ → ℝ)
    (hp : ∀ a, 0 < p a) (hm : ∀ x, 0 ≤ m x) (hrep : ∃ x ∈ Icc 1 N, 0 < m x) (r : ℝ)
    (hr : lotkaSum N p m r = 1) :
    (∀ a, (∀ x ∈ Icc 1 a, m x = 0) →
        survivalIndicator N p m r a = (generationTime N p m r)⁻¹) ∧
      (∀ a, survivalIndicator N p m r (a + 1) ≤ survivalIndicator N p m r a) ∧
      ∀ a, a + 1 ≤ N → 0 < m (a + 1) →
        survivalIndicator N p m r (a + 1) < survivalIndicator N p m r a := by
  have hT := generationTime_pos N p m hp hm hrep r
  have hweight (x : ℕ) : 0 < exp (-(r * x)) * survivorship p x :=
    mul_pos (exp_pos _) (prod_pos fun i _ ↦ hp i)
  refine ⟨?_, ?_, ?_⟩
  · intro a ha
    have htail : (∑ x ∈ Icc (a + 1) N, exp (-(r * x)) * survivorship p x * m x) =
        lotkaSum N p m r := by
      unfold lotkaSum
      refine sum_subset (fun x hx ↦ ?_) (fun x hx hnot ↦ ?_)
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hx
        exact mem_Icc.mpr ⟨by omega, hu⟩
      · obtain ⟨hl, hu⟩ := mem_Icc.mp hx
        have hxa : x ≤ a := by
          simp only [mem_Icc, hu, and_true] at hnot
          omega
        rw [ha x (mem_Icc.mpr ⟨hl, hxa⟩), mul_zero]
    rw [survivalIndicator, htail, hr, one_div]
  · intro a
    by_cases ha : a + 1 ≤ N
    · rw [survivalIndicator_eq_ite N p m r a, ite_eq_left ha]
      exact le_add_of_nonneg_right (div_nonneg (mul_nonneg (hweight _).le (hm _)) hT.le)
    · rw [survivalIndicator_eq_ite N p m r a, ite_eq_right ha,
        survivalIndicator_eq_ite N p m r (a + 1),
        ite_eq_right (show ¬ a + 1 + 1 ≤ N by omega)]
  · intro a ha hma
    rw [survivalIndicator_eq_ite N p m r a, ite_eq_left ha]
    exact lt_add_of_pos_right _ (div_pos (mul_pos (hweight _) hma) hT)

end Domains.Biology.Ecology.HamiltonForceOfSelection
