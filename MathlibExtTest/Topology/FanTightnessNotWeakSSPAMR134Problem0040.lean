/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040
import Mathlib.Topology.Instances.CantorSet

/-!
# Tests for fan tightness and weak sequence selection

These tests extract a counterexample with zero-convergent rows having no successful diagonal
selection, and exercise finite selection at the nonzero identity function on the Cantor set.

## References

* B. Tsaban, Selection principles in mathematics: A milestone of open problems, Note di
  Matematica 22 (2003/2004), arXiv:math/0312182, Problem 15.3 (M. Scheepers, Proc. Amer. Math. Soc.
  125 (1997), Problem 1).
-/

open Set Filter Topology MathlibExt.Topology.SelectionPrinciplesShared
open MathlibExt.Topology.FanTightnessNotWeakSSPAMR134Problem0040Wanted

namespace MathlibExtTest.Topology.FanTightnessNotWeakSSPAMR134Problem0040

example : ∃ X : Set ℝ, HasCountableFanTightness (Cp X) ∧
    ∃ f : ℕ → ℕ → Cp X, (∀ n, Tendsto (f n) atTop (𝓝 (cpZero X))) ∧
      ∀ k : ℕ → ℕ, cpZero X ∉ closure (range fun n => f n (k n)) := by
  classical
  have h := fanTightnessImpliesWeakSSP_refuted
  simp only [fanTightnessImpliesWeakSSP, not_forall] at h
  obtain ⟨X, hfan, hweak⟩ := h
  simp only [HasWeakSSP, not_forall, not_exists] at hweak
  obtain ⟨f, hrow, hdiag⟩ := hweak
  exact ⟨X, hfan, f, hrow, hdiag⟩

example (h : HasCountableFanTightness (Cp cantorSet)) :
    ∃ F : ℕ → Finset (Cp cantorSet),
      (∀ n, (F n : Set (Cp cantorSet)) ⊆ range (fun k : ℕ =>
        (⟨fun x : cantorSet => x.1 + 1 / ((n + k : ℕ) + 1 : ℝ),
          continuous_subtype_val.add continuous_const⟩ : Cp cantorSet))) ∧
      (⟨Subtype.val, continuous_subtype_val⟩ : Cp cantorSet) ∈
        closure (⋃ n, (F n : Set (Cp cantorSet))) := by
  let y : Cp cantorSet := ⟨Subtype.val, continuous_subtype_val⟩
  let f (n k : ℕ) : Cp cantorSet :=
    ⟨fun x => x.1 + 1 / ((n + k : ℕ) + 1 : ℝ), continuous_subtype_val.add continuous_const⟩
  apply h y (fun n => range (f n))
  intro n
  refine mem_closure_of_tendsto (f := f n) (b := atTop) ?_
    (Eventually.of_forall fun k => mem_range_self k)
  refine tendsto_subtype_rng.mpr (tendsto_pi_nhds.mpr fun x => ?_)
  have ht := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).comp
    (tendsto_add_atTop_nat n)
  simpa only [f, y, add_zero, Nat.add_comm n, Function.comp_def] using
    (tendsto_const_nhds (x := x.1)).add ht

end MathlibExtTest.Topology.FanTightnessNotWeakSSPAMR134Problem0040
