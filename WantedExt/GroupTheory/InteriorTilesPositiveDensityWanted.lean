/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Interior tiles have positive density along a right Følner sequence

Let `G` be a countable group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite and
nonempty, and let `T` be an `E`-tiling. The interior centers `Tₙ = {t ∈ T : tE ⊆ Fₙ}` have
uniformly positive density: there exist `α > 0` and `n₀` such that `|Tₙ| ≥ α * |Fₙ|` for every
`n ≥ n₀`.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Set.Card
public import MathlibExt.GroupTheory.GroupETiling
public import MathlibExt.GroupTheory.RightFolnerSequence

@[expose] public section

namespace MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted

/-!
Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.15 and equation (5.16), https://arxiv.org/abs/1707.08898v2.

A right Følner sequence is `RightFolner.IsRightFolnerSequence`; an `E`-tiling is
`MetaMathlibExt.IsETiling`, whose first conjunct gives the nonemptiness of `E`. The cardinality of
the set of interior centers is `Set.ncard`.
-/

open scoped Pointwise

/-- **Interior tiling centers.** For a set `T` of tiling centers, a finite shape `E`, and a finite
set `F`, the interior centers are those `t ∈ T` whose tile `tE` is fully contained in `F`. -/
def interiorTiles {G : Type*} [Group G] (T : Set G) (E F : Finset G) : Set G :=
  {t ∈ T | t • (E : Set G) ⊆ (F : Set G)}

/-- **Interior tiles have positive density along a right Følner sequence.** Let `G` be a countable
group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite, and let `T` be an `E`-tiling (so
`E` is nonempty). Then there exist `α > 0` and `n₀ ∈ ℕ` such that the interior centers
`Tₙ = {t ∈ T : tE ⊆ Fₙ}` satisfy `|Tₙ| ≥ α * |Fₙ|` for every `n ≥ n₀`. -/
def interiorTilesPositiveDensity : Prop :=
  ∀ (G : Type*) [Group G] [Countable G] [DecidableEq G] (F : ℕ → Finset G),
    RightFolner.IsRightFolnerSequence F →
    ∀ (E : Finset G) (T : Set G), MetaMathlibExt.IsETiling E T →
      ∃ α : ℝ, 0 < α ∧ ∃ n₀ : ℕ, ∀ n ≥ n₀,
        α * ((F n).card : ℝ) ≤ ((interiorTiles T E (F n)).ncard : ℝ)

/--
**Interior tiles have positive density along a right Følner sequence.** Let `G` be a countable
group with a right Følner sequence `(Fₙ)`, let `E ⊆ G` be finite, and let `T` be an `E`-tiling (so
`E` is nonempty). Then there exist `α > 0` and `n₀ ∈ ℕ` such that the interior centers
`Tₙ = {t ∈ T : tE ⊆ Fₙ}` satisfy `|Tₙ| ≥ α * |Fₙ|` for every `n ≥ n₀`.

Source: T. Ceccherini-Silberstein and M. Coornaert, *The Garden of Eden theorem: old and new*,
arXiv:1707.08898v2, Lemma 5.15 and equation (5.16), https://arxiv.org/abs/1707.08898v2.
-/
public theorem_wanted interiorTilesPositiveDensity_holds : interiorTilesPositiveDensity

end MathlibExt.GroupTheory.InteriorTilesPositiveDensityWanted
