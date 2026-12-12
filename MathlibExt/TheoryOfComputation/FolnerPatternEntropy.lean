/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Dynamics.SymbolicDynamics.FolnerPatternEntropy
public import MathlibExt.GroupTheory.RightFolnerSequence

/-!
# Pattern entropy upper bound

The pattern entropy of a nonempty set of configurations over a finite nonempty alphabet along a
right Følner sequence in a countable group is bounded by the logarithm of the alphabet's size.

## Main results

* `Cslib.FolnerPatternEntropyWanted.folner_pattern_entropy_le_log_card` proves this bound by
  counting restrictions on each nonempty window and bounding their normalized logarithms before
  taking limsup.

## References

* T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and new_,
  [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and the
  entropy bound immediately following it.
-/

@[expose] public section

namespace Cslib.FolnerPatternEntropyWanted

/-- **Pattern entropy upper bound.** For a countable group `G`, a finite nonempty alphabet `A`,
a right Følner sequence `F`, and a nonempty set `X` of configurations, the pattern entropy of `X`
along `F` is at most `log |A|`. The set `X` need be neither closed nor shift-invariant.

Source: T. Ceccherini-Silberstein and M. Coornaert, _The Garden of Eden theorem: old and
new_, [arXiv:1707.08898v2](https://arxiv.org/abs/1707.08898v2), §5.2, equation (5.12) and the
entropy bound immediately following it. -/
public theorem folner_pattern_entropy_le_log_card {G A : Type*}
    [Group G] [Countable G] [DecidableEq G] [Fintype A] [Nonempty A]
    (F : ℕ → Finset G) (hF : RightFolner.IsRightFolnerSequence F)
    (X : Set (G → A)) (hX : X.Nonempty) :
    patternEntropy F X ≤ Real.log (Fintype.card A) := by
  classical
  unfold patternEntropy
  refine Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le Filter.atTop (x := (0 : ℝ)) fun n ↦
      div_nonneg (Real.log_natCast_nonneg _) (Nat.cast_nonneg _))
    (Filter.Eventually.of_forall fun n ↦ ?_)
  have hcard : Nat.card ↥(patternSet X (F n)) ≤ (Fintype.card A) ^ (F n).card := by
    calc
      Nat.card ↥(patternSet X (F n)) ≤ Nat.card (↥(F n) → A) :=
        Nat.card_le_card_of_injective Subtype.val Subtype.val_injective
      _ = (Fintype.card A) ^ (F n).card := by
        rw [Nat.card_fun, Nat.card_eq_finsetCard, Nat.card_eq_fintype_card]
  obtain ⟨x, hx⟩ := hX
  have : Nonempty ↥(patternSet X (F n)) :=
    ⟨⟨fun e ↦ x (e : G), ⟨x, hx, rfl⟩⟩⟩
  have hlog := Real.log_le_log (Nat.cast_pos.mpr (Nat.card_pos (α := ↥(patternSet X (F n)))))
    ((Nat.cast_le (α := ℝ)).mpr hcard)
  rw [Nat.cast_pow, Real.log_pow] at hlog
  apply (div_le_iff₀ (Nat.cast_pos.mpr (Finset.card_pos.mpr (hF.1 n)))).mpr
  simpa only [mul_comm] using hlog

end Cslib.FolnerPatternEntropyWanted
