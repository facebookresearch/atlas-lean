/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith

/-!
# AIC pruning in nested models

A configuration is a finite set of free parameters. Its optimized deviance decreases as parameters
are freed, but its penalty increases. A bound at the largest model in an exchange block can rule
out strict improvement for the entire block, even when some models in it tie the incumbent.
-/

@[expose] public section

namespace NestedModel

/-- For a real optimized deviance `D` on finite parameter sets, the relative Akaike criterion of
`S` is `D S + 2 * S.card`: each free parameter contributes two units. A parameter count common
to all models is omitted from every score.

Sources: Jansen et al., *A method for the inference of cytokine interaction networks* (2022),
Eqs. (4)–(5), doi:10.1371/journal.pcbi.1010112. -/
noncomputable def aic {E : Type*} (D : Finset E → ℝ) (S : Finset E) : ℝ := D S + 2 * S.card

/-- For real optimized deviance `D`, incumbent `B`, and candidate size `n`, the deviance cutoff
is `D B + 2 * (B.card - n)`, with subtraction in the reals, even when `n > B.card`.

Sources: Jansen et al. (2022), Eq. (6), doi:10.1371/journal.pcbi.1010112. -/
noncomputable def cutoff {E : Type*} (D : Finset E → ℝ) (B : Finset E) (n : ℕ) : ℝ :=
  D B + 2 * ((B.card : ℝ) - n)

/-- A finite candidate `W` beats or ties the finite incumbent `B` in AIC exactly when its real
optimized deviance is at most the cutoff at `W.card`.

Sources: Jansen et al. (2022), Eqs. (4)–(6) and Remark 2, doi:10.1371/journal.pcbi.1010112. -/
theorem aic_le_iff {E : Type*} (D : Finset E → ℝ) (W B : Finset E) :
    aic D W ≤ aic D B ↔ D W ≤ cutoff D B W.card := by
  unfold aic cutoff
  constructor <;> intro h <;> linarith

/-- With candidate universe `O`, initial configuration `I`, incumbent `B` and deviance `D`, a
removal set `T` is essential if it is a nonempty subset of `I` and the deviance of `O \\ T` is
at least the incumbent's cutoff at size `I.card`. Equality suffices: ties need not be enumerated.

Sources: Jansen et al. (2022), Definition 4, doi:10.1371/journal.pcbi.1010112. -/
def Essential {E : Type*} [DecidableEq E] (D : Finset E → ℝ) (O I B T : Finset E) : Prop :=
  T.Nonempty ∧ T ⊆ I ∧ cutoff D B I.card ≤ D (O \ T)

/-- For antitone deviance `D`, if `T` is essential for `O, I, B`, no `W ⊆ O \\ T` has deviance
strictly below the incumbent's cutoff at size `I.card`, regardless of the size of `W`.

Sources: Jansen et al. (2022), Lemma 1, doi:10.1371/journal.pcbi.1010112. -/
theorem Essential.cutoff_le {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) {O I B T W : Finset E}
    (hT : Essential D O I B T) (hW : W ⊆ O \ T) : cutoff D B I.card ≤ D W :=
  hT.2.2.trans (hD hW)

/-- For antitone deviance `D`, if `T` is essential for `O, I, B` and `T ⊆ U ⊆ I`, then `U`
is essential for the same universe, initial configuration and incumbent.

Sources: Jansen et al. (2022), Lemma 2, doi:10.1371/journal.pcbi.1010112. -/
theorem Essential.of_superset {E : Type*} [DecidableEq E]
    {D : Finset E → ℝ} (hD : Antitone D) {O I B T U : Finset E}
    (hT : Essential D O I B T) (hTU : T ⊆ U) (hUI : U ⊆ I) : Essential D O I B U :=
  ⟨Finset.Nonempty.mono hTU hT.1, hUI, hT.cutoff_le hD (Finset.sdiff_subset_sdiff_right O hTU)⟩

/-- If `W ⊆ O` has the same size as `I`, it is obtained from `I` by removing a subset `T` of
`I` and adding equally many elements `R` of `O \\ I`. The empty exchange is allowed.

Sources: Jansen et al. (2022), Remark 3, doi:10.1371/journal.pcbi.1010112. -/
theorem exists_exchange {E : Type*} [DecidableEq E]
    {O I W : Finset E} (hW : W ⊆ O) (hcard : W.card = I.card) :
    ∃ T ⊆ I, ∃ R ⊆ O \ I, R.card = T.card ∧ R ∪ (I \ T) = W := by
  refine ⟨I \ W, Finset.sdiff_subset, W \ I, Finset.sdiff_subset_sdiff_left I hW,
    Finset.card_sdiff_comm hcard, ?_⟩
  ext e
  simp only [Finset.mem_union, Finset.mem_sdiff]
  tauto

end NestedModel
