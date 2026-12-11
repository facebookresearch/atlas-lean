/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Combinatorics.Matching.PerfectMatching
public import MathlibExt.InformationTheory.Typical.AEP
import Mathlib.Analysis.Convex.StdSimplex
import MathlibExt.GameTheory.MixedPayoffProductMeasure
import MathlibExt.Analysis.Convex.StdSimplexWeights

/-!
# Maximum entropy with prescribed labelled perfect-matching marginals

The convex hull of the matching indicators is precisely the range of the mean map on laws.
On the compact finite probability simplex the mean map and entropy in nats are continuous.
Fixing the mean cuts out a closed fiber, including over the boundary of the polytope.
We optimize on this fiber and return a probability mass function on the matchings themselves.
-/

open Convexity InformationTheory

namespace EndpointMapMultigraph

variable {V E : Type*} [Fintype E]

local notation "Ω(" a "," b ")" => {M : Finset _ // IsLabelledPerfectMatching a b M}

open Classical in
/-- **Edge marginals of a perfect-matching law.** Given endpoint maps on finitely many labelled
edges and a probability law on the perfect matchings, the marginal of a label is the probability
that the selected matching contains it. Parallel edges have separate coordinates.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[§1, equation (1), p. 1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=1).
The paper assumes a finite loopless multigraph; degree-one matchings here cannot select loops. -/
@[expose] public noncomputable def matchingEdgeMarginals (a b : E → V) (p : PMF Ω(a,b)) : E → ℝ :=
  fun e => ∑ M, (p M).toReal * labelledEdgeIndicator M.val e

open Classical in
/-- **Supremal entropy at fixed matching marginals.** For endpoint maps on a finite labelled edge
set and a vector $x$, take the supremum of the entropies of all perfect-matching laws with edge
marginals $x$. Entropy is measured with natural logarithms and $0\log 0=0$. If no law has
marginals $x$, the value is $0$ by convention; it is not the entropy of a feasible law.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[§1, equation (1), p. 1](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=1),
uses a maximum on the feasible polytope of a finite loopless multigraph. -/
@[expose] public noncomputable def maxMatchingEntropy (a b : E → V) (x : E → ℝ) : ℝ :=
  sSup (shannonEntropyNats '' {p | matchingEdgeMarginals a b p = x})

-- Every probability mass function on a finite type comes from a point of the real simplex.
private lemma simplex_surj {ι : Type*} [Fintype ι] (p : PMF ι) :
    ∃ w : StdSimplex ℝ ι, w.toPMF = p := by
  let w := StdSimplex.ofWeights (fun i => (p i).toReal) (fun _ => ENNReal.toReal_nonneg)
    (by rw [← tsum_fintype (L := .unconditional _), ← ENNReal.tsum_toReal_eq p.apply_ne_top,
      p.tsum_coe, ENNReal.toReal_one])
  refine ⟨w, PMF.ext fun i => ?_⟩
  rw [StdSimplex.toPMF_apply, StdSimplex.ofWeights_weights,
    ENNReal.ofReal_toReal (p.apply_ne_top i)]

private lemma continuous_lawEntropy {ι : Type*} [Fintype ι] :
    Continuous (fun w : StdSimplex ℝ ι => shannonEntropyNats w.toPMF) := by
  simp only [shannonEntropyNats, StdSimplex.toReal_toPMF_apply]
  fun_prop

-- Passing from indicator generators to the range of the mean does not require any strict
-- positivity: a point mass maps to its own matching indicator.
open Classical in
private lemma exists_simplex_mean (a b : E → V) {x : E → ℝ}
    (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ w : StdSimplex ℝ Ω(a,b), matchingEdgeMarginals a b w.toPMF = x := by
  classical
  let z (M : Ω(a,b)) := labelledEdgeIndicator M.val
  let F := StdSimplex.affineMapMk (R := ℝ) z
  have hx' : x ∈ Set.range F := by
    rw [labelledPerfectMatchingPolytope_eq_convexHull] at hx
    apply convexHull_min (t := Set.range F) _ F.convex_range hx
    rintro _ ⟨M, hM, rfl⟩
    exact ⟨.single ⟨M, hM⟩, StdSimplex.affineMapMk_single z _⟩
  obtain ⟨w, rfl⟩ := hx'
  refine ⟨w, ?_⟩
  ext e
  simp [F, StdSimplex.affineMapMk_apply_eq_sum_of_fintype, matchingEdgeMarginals,
    Finset.sum_apply, z]

/-- **Feasible matching marginals are precisely the perfect-matching polytope.** With finitely
many edge labels, a real vector is the marginal vector of a probability law on labelled perfect
matchings exactly when it lies in the convex hull of their indicators.

Source: M. Singh and N. K. Vishnoi, *Entropy, Optimization and Counting*,
[§2.3, Figure 1 and preceding paragraph, p. 11](https://arxiv.org/pdf/1304.8108v1#page=11),
for a finite family of indicator vectors, specialized here to labelled perfect matchings. -/
public theorem range_matchingEdgeMarginals (a b : E → V) :
    Set.range (matchingEdgeMarginals a b) = labelledPerfectMatchingPolytope a b := by
  classical
  ext x
  constructor
  · rintro ⟨p, rfl⟩
    obtain ⟨w, rfl⟩ := simplex_surj p
    rw [labelledPerfectMatchingPolytope_eq_convexHull]
    apply mem_convexHull_of_exists_fintype (s := {y | ∃ M, IsLabelledPerfectMatching a b M ∧
        y = labelledEdgeIndicator M}) (fun M => w.weights M)
      (fun M => labelledEdgeIndicator M.val) (fun M => w.weights_nonneg M) w.total_of_fintype
      (fun M => ⟨M.val, M.property, rfl⟩)
    ext e
    simp [matchingEdgeMarginals, Finset.sum_apply]
  · intro hx
    obtain ⟨w, hw⟩ := exists_simplex_mean a b hx
    exact ⟨w.toPMF, hw⟩

open Classical in
private lemma attained (a b : E → V) {x : E → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ p : PMF Ω(a,b), matchingEdgeMarginals a b p = x ∧
      IsGreatest (shannonEntropyNats '' {q | matchingEdgeMarginals a b q = x})
        (shannonEntropyNats p) := by
  classical
  let fiber := {w : StdSimplex ℝ Ω(a,b) | matchingEdgeMarginals a b w.toPMF = x}
  have hmean : Continuous (fun w : StdSimplex ℝ Ω(a,b) => matchingEdgeMarginals a b w.toPMF) := by
    apply continuous_pi
    intro e
    change Continuous (fun w : StdSimplex ℝ Ω(a,b) =>
      ∑ M, (w.toPMF M).toReal * labelledEdgeIndicator M.val e)
    simp_rw [StdSimplex.toReal_toPMF_apply]
    fun_prop
  have hK : IsCompact fiber := (isClosed_eq hmean continuous_const).isCompact
  obtain ⟨w, hw⟩ := exists_simplex_mean a b hx
  obtain ⟨v, hv, hmax⟩ := hK.exists_isMaxOn ⟨w, hw⟩ continuous_lawEntropy.continuousOn
  refine ⟨v.toPMF, hv, ⟨v.toPMF, hv, rfl⟩, ?_⟩
  rintro _ ⟨q, hq, rfl⟩
  obtain ⟨u, rfl⟩ := simplex_surj q
  exact hmax hq

open Classical in
/-- **Maximum entropy is attained at every feasible matching marginal.** Let $x$ belong to the
perfect-matching polytope of a finite loopless multigraph with distinct edge labels. Some law on
its perfect matchings has edge marginals $x$ and entropy equal to the supremum at $x$, with
natural logarithms and $0\log 0=0$. No edge marginal is required to be positive.

Source: OpenAI, *Entropy and Face Dimension of the Perfect-Matching Polytope* (23 September 2026),
[§3, Lemma 3.1, p. 10](https://raw.githubusercontent.com/openai/math/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Entropy-and-Face-Dimension-of-the-Perfect-Matching-Polytope-September-23-2026/main.pdf#page=10),
attainment clause. The finite loopless graph convention is retained; only finiteness of the
matching family is needed for the compactness argument. -/
public theorem exists_matchingLaw_entropy_eq_max [_finite : Finite V] (a b : E → V)
    (_loopless : ∀ e, a e ≠ b e) {x : E → ℝ} (hx : x ∈ labelledPerfectMatchingPolytope a b) :
    ∃ p : PMF Ω(a,b), matchingEdgeMarginals a b p = x ∧
      shannonEntropyNats p = maxMatchingEntropy a b x := by
  obtain ⟨p, hp, hbest⟩ := attained a b hx
  exact ⟨p, hp, hbest.csSup_eq.symm⟩

end EndpointMapMultigraph
