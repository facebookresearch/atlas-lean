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

/-- **Pure simplicial complex of dimension `d`.** A finite family `K` of finite subsets of `ℕ`
is pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`) and every face
`σ ∈ K` is contained in some `d`-dimensional face, that is, some member of `facesOfCard K (d+1)`
(faces with `d + 1` vertices).

`IsSimplicialComplex` is downward closure (`∀ σ ∈ K, ∀ τ ⊆ σ, τ ∈ K`), so every nonempty `K`
contains `∅` and `facesOfCard K 0 = {∅}`. This matches the sources' `X(-1) = {∅}` convention
(Oppenheim: `Σ(-1)` is the singleton `{∅}`; Lubotzky: `X(-1)` is comprised of the empty set),
so no extra `∅ ∈ K` hypothesis is needed. -/
def IsPure (K : Finset (Finset ℕ)) (d : ℕ) : Prop :=
  IsSimplicialComplex K ∧ ∀ σ ∈ K, ∃ τ ∈ facesOfCard K (d + 1), σ ⊆ τ

/-- **Full-support probability distribution on `k`-faces.** A function `prob : Finset ℕ → ℝ`
is a weighting of the `k`-vertex faces of `K` when it vanishes outside `facesOfCard K k`, is
strictly positive on `facesOfCard K k` (full support), and sums to `1` over `facesOfCard K k`.
For `k = d + 1` this is a weighting of a pure `d`-dimensional complex; for `k ≤ d + 1` it is
a face distribution. The sum condition forces `facesOfCard K k` to be nonempty. -/
def IsWeighting (K : Finset (Finset ℕ)) (k : ℕ) (prob : Finset ℕ → ℝ) : Prop :=
  (∀ σ ∉ facesOfCard K k, prob σ = 0) ∧
    (∀ σ ∈ facesOfCard K k, 0 < prob σ) ∧
    (∑ σ ∈ facesOfCard K k, prob σ = 1)

/-- **Uniform weighting.** The default top distribution: each `d`-face gets `1` over the number
of `d`-faces, and every other finite set gets `0`. It is a weighting when the `d`-face set is
nonempty (`uniformWeighting_isWeighting`). -/
noncomputable def uniformWeighting (K : Finset (Finset ℕ)) (d : ℕ) :
    Finset ℕ → ℝ :=
  fun σ => if σ ∈ facesOfCard K (d + 1) then
    1 / ((facesOfCard K (d + 1)).card : ℝ) else 0

/-- **Uniform weighting is a weighting.** For a finite family `K` of finite subsets of `ℕ`
whose `d`-face set `facesOfCard K (d + 1)` is nonempty, the uniform top distribution
(`uniformWeighting K d`) is a full-support probability distribution on the `d`-faces
(`IsWeighting K (d + 1)`): each `d`-face gets mass `1` over the positive number of `d`-faces,
and the masses sum to `1`. This discharges the top-distribution hypothesis of
`faceDistribution_isWeighting` for the page's default `Π_d` (uniform on `X(d)`). -/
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

/-- **Induced face distribution (downward rule).** Given a top distribution `probTop` on the
`d`-faces of `K`, the induced distribution on faces with `k` vertices (dimension `k - 1`) sends
`τ ∈ facesOfCard K k` to `(1 / ((d+1).choose k)) * ∑ σ ∈ X(d), τ ⊆ σ, probTop σ`, and every
other finite set to `0`. This is the law of a uniformly random `k`-subset of a `probTop`-random
`d`-face. -/
noncomputable def faceDistribution (K : Finset (Finset ℕ)) (d k : ℕ)
    (probTop : Finset ℕ → ℝ) : Finset ℕ → ℝ :=
  fun τ => if τ ∈ facesOfCard K k then
    (1 / ((d + 1).choose k : ℝ)) *
      ∑ σ ∈ (facesOfCard K (d + 1)).filter (fun σ => τ ⊆ σ), probTop σ
    else 0

/-- **Face distributions are full-support probability distributions.** Let `K` be pure of
dimension `d` (`IsPure`) with a full-support probability distribution `probTop` on its `d`-faces
(`IsWeighting K (d+1)`). Then for every `k ≤ d + 1` (that is, `-1 ≤ i ≤ d` with `k = i + 1`),
the downward-rule distribution `faceDistribution K d k probTop` is a full-support probability
distribution on the faces with `k` vertices. Purity and the top full support force every lower
face set to be nonempty, so no extra nonemptiness hypothesis is needed.

At the `k = 0` endpoint (`i = -1`), `facesOfCard K 0 = {∅}` because `IsSimplicialComplex` is
downward-closed and `IsWeighting K (d+1)` forces `K` nonempty; the downward rule then gives
`Π_0(∅) = 1`. With `probTop := uniformWeighting K d` (a weighting by
`uniformWeighting_isWeighting` when the `d`-faces are nonempty), this is the page's default
uniform `Π_d`.

Sources: I. Oppenheim, "Local spectral expansion approach to high dimensional expanders
Part I: Descent of spectral gaps", Discrete & Computational Geometry 59 (2018) 293-330,
arXiv:1709.04431; I. Dinur, T. Kaufman, "High dimensional expanders imply agreement
expanders", FOCS (2017), ECCC TR17-089; A. Lubotzky, "High dimensional expanders",
Proceedings of the ICM (2018), arXiv:1712.02526. -/
public theorem_wanted faceDistribution_isWeighting
    (K : Finset (Finset ℕ)) (d k : ℕ) (probTop : Finset ℕ → ℝ)
    (hK : IsPure K d) (hProb : IsWeighting K (d + 1) probTop)
    (hk : k ≤ d + 1) :
    IsWeighting K k (faceDistribution K d k probTop)

end MathlibExt.Combinatorics.PureWeightedSimplicialComplexWanted
