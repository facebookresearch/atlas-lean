/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.InformationTheory.PublicSeedReuse
import Mathlib.Tactic.NormNum

/-!
# Small one-use distance and large many-use distance

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, Definition 6.16, pp. 178–179, retains the seed in the joint law. The
two-row amplification and dependent-bit contrast here are finite diagnostics of iid reuse. -/

set_option linter.style.whitespace true
set_option linter.unusedFintypeInType true

public section

open MathlibExt.InformationTheory.PublicSeedReuse MathlibExt.Probability.FiniteStatisticalDistance
open MathlibExt.Probability.MarkovMixing Finset Filter
open scoped Topology

namespace PublicSeedReuseTest

/-- **From half a percent to almost one half.** For a uniform Boolean seed, one output row
is uniform on all 100 symbols and the other uniform on 99. With iid draws, TV is exactly
$(1-(99/100)^t)/2$. It is $1/200$ at one use, exceeds $47/100$ at 300 uses and tends to $1/2$.

Source: S. P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf),
published December 2012, §6.3.2, p. 191, describes a same-hash block application; this
particular iid pair of conditional laws and its limiting error are calculated here. -/
theorem amplification :
    let T := (univ : Finset (Fin 100)).erase 0
    let p := fun (h : Bool) (y : Fin 100) ↦ if h then
      (if y ∈ T then (99 : ℝ)⁻¹ else 0) else uniform (Fin 100) y
    let err := reuse (uniform Bool) p
    (∀ t, err t = (1 - (99/100 : ℝ)^t)/2) ∧ err 1 = 1/200 ∧ 47/100 < err 300 ∧
      Tendsto err atTop (𝓝 (1/2)) := by
  intro T p err
  have hc : T.card = 99 := by simp [T]
  have eqn t : err t = (1 - (99/100 : ℝ)^t)/2 := by
    have h := restricted T (card_pos.mp (by omega)) t
    simp only [hc, Fintype.card_fin] at h
    change reuse _ _ _ = _; rw [reuse, tvDist_sharedMass (fun b ↦ by dsimp [uniform]; positivity)]
    have hz : p false = uniform (Fin 100) := rfl
    have hp : p true = (fun y ↦ if y ∈ T then ((99 : ℕ) : ℝ)⁻¹ else 0) := rfl
    rw [Fintype.sum_bool, hz, hp, tvDist_self, mul_zero, add_zero, h]; norm_num [uniform]; ring
  refine ⟨eqn, ?_, ?_, ?_⟩
  · rw [eqn]; norm_num
  · rw [eqn, show (300 : ℕ) = 10*30 by decide, pow_mul]
    have h₁ : (99/100 : ℝ)^(10 : ℕ) ≤ 91/100 := by norm_num
    have h₂ : (91/100 : ℝ)^(30 : ℕ) < 6/100 := by norm_num
    linarith [pow_le_pow_left₀ (by positivity) h₁ 30]
  · have H := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 99/100)
        (by norm_num : (99/100 : ℝ) < 1)
    simp_rw [show err = _ from funext eqn]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub H |>.div_const 2

-- Equal uniform marginals are not enough: repeating one fair bit twice has distance one half.
example : tvDist (fun z : Bool × Bool ↦ if z.1 = z.2 then (1/2 : ℝ) else 0)
    (fun _ ↦ (1/4 : ℝ)) = 1/2 := by
  norm_num [tvDist_eq_sum_abs_sub_div_two, Fintype.sum_prod_type, Fintype.sum_bool]

end PublicSeedReuseTest
