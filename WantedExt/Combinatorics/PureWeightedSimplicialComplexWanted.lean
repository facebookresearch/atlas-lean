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

/-- **Pure simplicial complex of dimension `d`.** A finite family `K` of finite subsets of `ℕ` is
pure of dimension `d` when it is a simplicial complex (`IsSimplicialComplex`: `σ ∈ K` and `τ ⊆ σ`
imply `τ ∈ K`) and every face `σ ∈ K` is contained in some member of `facesOfCard K (d + 1)`, a face
with `d + 1` vertices.

Remarks.

Lubotzky (ICM 2018, Section 2.1) fixes `d` as the largest dimension of a face; here `d` is a
parameter, so the empty family is pure of every dimension.

A consequence, not part of the definition: downward closure puts `∅` in every nonempty `K`, so
`facesOfCard K 0 = {∅}`, the sources' convention `X(-1) = {∅}`. -/
def IsPure (K : Finset (Finset ℕ)) (d : ℕ) : Prop :=
  IsSimplicialComplex K ∧ ∀ σ ∈ K, ∃ τ ∈ facesOfCard K (d + 1), σ ⊆ τ

/-- **Full-support probability distribution on faces with `k` vertices.** A function
`prob : Finset ℕ → ℝ` is a weighting of the faces of `K` with `k` vertices when `prob σ = 0` for
`σ ∉ facesOfCard K k`, `prob σ > 0` for `σ ∈ facesOfCard K k`, and
`∑ σ ∈ facesOfCard K k, prob σ = 1`.

If `K` is pure of dimension `d`, a weighting at `k = d + 1` is a top weighting. At lower ranks
the predicate describes any full-support law on that rank, not necessarily the one induced from a
given top law.

Remarks.

Dinur and Kaufman (FOCS 2017, Section 3.1) start from a pure complex with an arbitrary probability
distribution on its top faces; they do not define a weighting as an arbitrary real function at one
rank, as this predicate does.

A consequence, not part of the definition: the sum condition forces `facesOfCard K k` to be
nonempty. -/
def IsWeighting (K : Finset (Finset ℕ)) (k : ℕ) (prob : Finset ℕ → ℝ) : Prop :=
  (∀ σ ∉ facesOfCard K k, prob σ = 0) ∧
    (∀ σ ∈ facesOfCard K k, 0 < prob σ) ∧
    (∑ σ ∈ facesOfCard K k, prob σ = 1)

/-- **Uniform weighting.** The function that gives each face with `d + 1` vertices of `K` the mass
`1 / |facesOfCard K (d + 1)|` and every other finite set `0`. It is a weighting when that face set
is nonempty (`uniformWeighting_isWeighting`).

Remarks.

Lubotzky (ICM 2018, Section 3.2) uses a finite pure complex of dimension `d`, with mass `1/|X(d)|`
on each top face; here the formula applies to any family and is identically `0` when `K` has no face
with `d + 1` vertices. -/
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

Lubotzky (ICM 2018, Section 3.2) states this weighting for a finite pure complex of dimension `d`;
here only a nonempty top rank is needed. -/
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

/-- **Induced face distribution (downward rule).** Given `probTop : Finset ℕ → ℝ`, the function on
finite sets that sends `τ ∈ facesOfCard K k` to
`(1 / C(d + 1, k)) * ∑ σ ∈ facesOfCard K (d + 1), τ ⊆ σ, probTop σ` and every other finite set to
`0`.

Remarks.

Dinur and Kaufman (FOCS 2017, Section 3.1) start from a pure complex of dimension `d` with a
probability distribution on its top faces, and sample a lower face by drawing a top face from that
distribution and then deleting vertices at random. When `K` is a simplicial complex, `probTop` is a
probability distribution on its faces with `d + 1` vertices and `k ≤ d + 1`, the formula above is
the law of a uniformly random `k`-subset of a `probTop`-random top face; unlike the source, this
needs no purity.

Outside that setting the formula need not be a probability law: for `k > d + 1` its total mass is
`0`. Oppenheim's balanced weights are unnormalized, so they are not these probabilities. -/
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
downward-closed and `IsWeighting K (d+1)` forces `K` nonempty; the downward rule then gives the
empty face mass one (`Π_{-1}(∅) = 1` in the page's dimension notation). With
`probTop := uniformWeighting K d` (a weighting by `uniformWeighting_isWeighting` when the `d`-faces
are nonempty), this is the page's default uniform `Π_d`.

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
