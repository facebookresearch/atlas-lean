/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Pure weighted simplicial complexes and their face distributions

A pure `d`-dimensional complex with a full-support distribution on its `d`-faces induces face
distributions on all dimensions by the downward rule.

Sources:
I. Oppenheim, "Local spectral expansion approach to high dimensional expanders Part I:
Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330,
arXiv:1709.04431.
I. Dinur, T. Kaufman, "High dimensional expanders imply agreement expanders", FOCS (2017),
ECCC TR17-089.
A. Lubotzky, "High dimensional expanders", Proceedings of the ICM (2018), arXiv:1712.02526.
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Combinatorics.RationalSimplicialHomologyShared
public import Mathlib.Data.Nat.Choose.Basic
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Basic.Real.Basic
public import MathlibExt.Combinatorics.PureWeightedSimplicialComplex

@[expose] public section

namespace MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted

open MathlibExt.Combinatorics.RationalSimplicialHomologyShared (IsSimplicialComplex facesOfCard)
open scoped BigOperators

/-!
# Pure weighted simplicial complexes and their face distributions

A finite simplicial complex `K` on vertex set `ℕ` (`IsSimplicialComplex`) is pure of dimension
`d` (`IsPure`) when every face lies in some `d`-face. A weighting (`IsWeighting K (d + 1)`) is
a full-support probability distribution on the `d`-faces. It induces face distributions
(`faceDistribution`) on `k`-faces for `k ≤ d + 1` (dimension `-1 ≤ i ≤ d` with `k = i + 1`) by
the downward rule: a uniformly random `k`-subset of a top-random `d`-face. The default top
distribution is uniform (`uniformWeighting`, a weighting by `uniformWeighting_isWeighting`).

The empty-face endpoint follows the sources' convention `X(-1) = {∅}`: `IsSimplicialComplex`
is downward-closed, so `facesOfCard K 0 = {∅}` for every nonempty `K`.
-/

/-- **Uniform weighting.** The function that gives each face with `d + 1` vertices of `K` the mass
`1 / |facesOfCard K (d + 1)|` and every other finite set `0`. It is a weighting when that face set
is nonempty (`uniformWeighting_isWeighting`).

Remarks.

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §3.2) gives a finite pure
simplicial complex of dimension `d` the weight
`w(F) = |{G ∈ X(d) : G ⊇ F}| / (|X(d)| · C(d + 1, i + 1))` for `F ∈ X(i)`, which at the top rank is
`1/|X(d)|`. Here the top-rank formula is applied to any family and is identically `0` when `K` has
no face with `d + 1` vertices. -/
noncomputable def uniformWeighting (K : Finset (Finset ℕ)) (d : ℕ) :
    Finset ℕ → ℝ :=
  fun σ => if σ ∈ facesOfCard K (d + 1) then
    1 / ((facesOfCard K (d + 1)).card : ℝ) else 0

/-- **Uniform weighting is a weighting.** For a finite family `K` of finite subsets of `ℕ` whose
face set `facesOfCard K (d + 1)` is nonempty, `uniformWeighting K d` is a full-support probability
distribution on that face set (`IsWeighting K (d + 1)`): each face gets mass `1` over the positive
number of faces, and the masses sum to `1`. This discharges the top-distribution hypothesis of
`faceDistribution_isWeighting` for the page's default `Π_d` (uniform on `X(d)`).

Remarks.

**The source's claims beyond the statement above.** Lubotzky (ICM 2018, §3.2) notes that his weight
"is a probability measure on X(i)"; at the top rank of a finite pure complex of dimension `d` this
is the statement above. Here only a nonempty top rank is needed. -/
theorem uniformWeighting_isWeighting (K : Finset (Finset ℕ)) (d : ℕ)
    (hne : (facesOfCard K (d + 1)).Nonempty) :
    IsWeighting K (d + 1) (uniformWeighting K d) := by
  have hcard : 0 < ((facesOfCard K (d + 1)).card : ℝ) :=
    Nat.cast_pos.mpr (Finset.card_pos.mpr hne)
  have hval : ∀ σ ∈ facesOfCard K (d + 1),
      uniformWeighting K d σ = 1 / ((facesOfCard K (d + 1)).card : ℝ) := by
    intro σ hσ
    simp only [uniformWeighting, hσ, ↓reduceIte]
  refine ⟨?_, ?_, ?_⟩
  · intro σ hσ
    simp only [uniformWeighting, hσ, ↓reduceIte]
  · intro σ hσ
    rw [hval σ hσ]
    exact one_div_pos.mpr hcard
  · rw [Finset.sum_congr rfl hval, Finset.sum_const, nsmul_eq_mul]
    exact mul_one_div_cancel (ne_of_gt hcard)

end MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted
