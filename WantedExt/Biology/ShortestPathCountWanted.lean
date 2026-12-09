/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Batteries.Util.ProofWanted
public import Mathlib.Algebra.MvPolynomial.Rename
public import Mathlib.Combinatorics.Quiver.Path
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-! # Distribution of the number of shortest paths by x-polynomials -/

@[expose] public section

namespace WantedExt.Biology.ShortestPathCountWanted

open MeasureTheory
open scoped BigOperators

noncomputable section

/-- Edge identities along a quiver path, in reverse traversal order. -/
def edgeLabels {V E : Type*} [Quiver V]
    (label : {a b : V} → (a ⟶ b) → E) {s t : V} : Quiver.Path s t → List E
  | .nil => []
  | .cons q e => label e :: edgeLabels label q

open Classical in
/-- The edges used by at least one indexed path. -/
def usedEdges {I E : Type*} [Fintype I] (H : I → Finset E) : Finset E :=
  Finset.univ.biUnion H

open Classical in
/-- Present paths in the edge realization `A`. -/
def presentPaths {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : Finset I :=
  Finset.univ.filter (fun i => H i ⊆ A)

open Classical in
/-- Number of present paths of minimum length; the empty family gives zero. -/
def shortestCount {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : ℕ :=
  ((presentPaths H A).filter fun i =>
    ∀ j ∈ presentPaths H A, (H i).card ≤ (H j).card).card

open Classical in
/-- Largest value of `shortestCount H A` over all edge realizations `A ⊆ usedEdges H`,
realizations of probability zero included. -/
def maxCount {I E : Type*} [Fintype I] (H : I → Finset E) : ℕ :=
  (usedEdges H).powerset.sup (shortestCount H)

open Classical in
/-- Probability weight of a presence/absence pattern on the edge set `F`. -/
def patternWeight {E : Type*} (p : E → ℝ) (F A : Finset E) : ℝ :=
  ∏ e ∈ F, if e ∈ A then p e else 1 - p e

open Classical in
/-- The edge polynomial of `e`: `p e` times the product of the variables of the paths through
`e`, plus `1 - p e`. -/
def edgeFactor {I E : Type*} [Fintype I] (H : I → Finset E)
    (p : E → ℝ) (e : E) : MvPolynomial I ℝ :=
  MvPolynomial.C (p e) *
      ∏ i ∈ Finset.univ.filter (fun i => e ∈ H i), MvPolynomial.X i +
    MvPolynomial.C (1 - p e)

open Classical in
/-- Product of the factors already processed. -/
def edgeProduct {I E : Type*} [Fintype I] (H : I → Finset E)
    (p : E → ℝ) (F : Finset E) : MvPolynomial I ℝ :=
  ∏ e ∈ F, edgeFactor H p e

open Classical in
/-- Path exponents of the expansion summand indexed by the present edge set `A`. -/
def pathExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (A : Finset E) : I →₀ ℕ :=
  ∑ i, Finsupp.single i (H i ∩ A).card

open Classical in
/-- Counts completed paths by length, including paths of length zero. -/
def collapsedExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (c : I →₀ ℕ) : ℕ →₀ ℕ :=
  ∑ i ∈ Finset.univ.filter (fun i => c i = (H i).card),
    Finsupp.single (H i).card 1

open Classical in
/-- Sends each monomial `a ∏ x_i^{c_i}` to `a ∏_l t_l^{n_l}`, where `n_l` counts the paths of
length `l` whose exponent equals their length (`collapsedExponent`), and extends additively. -/
def collapse {I E : Type*} [Fintype I] (H : I → Finset E)
    (P : MvPolynomial I ℝ) : MvPolynomial ℕ ℝ :=
  ∑ c ∈ P.support, MvPolynomial.monomial (collapsedExponent H c) (P.coeff c)

open Classical in
/-- Multiplicity at the smallest occurring length, or zero for a constant monomial. -/
def selectedCount (d : ℕ →₀ ℕ) : ℕ :=
  if h : d.support.Nonempty then d (d.support.min' h) else 0

open Classical in
/-- Sends each length monomial `a ∏_l t_l^{d_l}` to `a y^{d_r}`, where `r` is the smallest length
with `d_r > 0` (`y^0` when `d = 0`; `selectedCount`), and extends additively. -/
def select (P : MvPolynomial ℕ ℝ) : Polynomial ℝ :=
  ∑ d ∈ P.support, Polynomial.monomial (selectedCount d) (P.coeff d)

open Classical in
/-- Collapse just path `i`; other path variables and length variables have distinct tags. -/
def collapsedAtExponent {I E : Type*} [Fintype I] (H : I → Finset E)
    (i : I) (c : I →₀ ℕ) : Sum I ℕ →₀ ℕ :=
  (∑ j ∈ Finset.univ.erase i, Finsupp.single (Sum.inl j) (c j)) +
    if c i = (H i).card then Finsupp.single (Sum.inr (H i).card) 1 else 0

open Classical in
/-- Monomial-wise early collapse of one completed path. -/
def collapseAt {I E : Type*} [Fintype I] (H : I → Finset E)
    (i : I) (P : MvPolynomial I ℝ) : MvPolynomial (Sum I ℕ) ℝ :=
  ∑ c ∈ P.support, MvPolynomial.monomial (collapsedAtExponent H i c) (P.coeff c)

open Classical in
/-- Terms containing a completed length-`k` path and no completed shorter path. -/
def eligiblePart {I E : Type*} [Fintype I] (H : I → Finset E)
    (k : ℕ) (P : MvPolynomial I ℝ) : MvPolynomial I ℝ :=
  ∑ c ∈ P.support.filter (fun c =>
      (∃ i, (H i).card = k ∧ c i = (H i).card) ∧
        ∀ i, (H i).card < k → c i ≠ (H i).card),
    MvPolynomial.monomial c (P.coeff c)

open Classical in
/-- For a finite independent-edge network, the collapsed and selected x-polynomial is
the probability generating polynomial of the number of shortest present paths, and its
coefficients give the expectation. The indexed expansion has one summand per edge pattern;
equal monomials may merge and zero-weight summands may disappear.

The enumeration contains every vertex-simple `s`–`t` quiver path exactly once. Edge labels
identify the independently sampled edges and do not repeat within a simple path. Directed
edges retain their orientation; opposite arrows may share a label for an undirected edge.
Lengths count edges. When `s = t`, the empty path is included and collapse checks all path
indices, including those absent from exponent support. Only edges on some path are sampled
by `μ`; its product mass formula expresses their independence. Finite vertices, edge identities
and path indices make the expansion, maximum and expectation finite.

Early collapse commutes with the remaining factors once all edges of the selected path have
been processed. Early select finalizes the eligible terms once every path of length at most
the current length is resolved; terms with a shorter present path have already been removed.
The selection equality aggregates all remaining presence/absence patterns, whose total mass
is one, rather than identifying their individual probability weights.

Source: Y. Ren, A. Ay and T. Kahveci, "Shortest path counting in probabilistic biological
networks", BMC Bioinformatics (2018), Definition 1, Eqs. (2)–(8), Theorem 1,
Corollary 1 and Lemma 1, https://doi.org/10.1186/s12859-018-2480-z. -/
public theorem_wanted shortestCount_distribution
    {V E I : Type*} [Fintype V] [Fintype E] [Fintype I] [Quiver V]
    [MeasurableSpace (Finset E)] [MeasurableSingletonClass (Finset E)]
    (s t : V) (label : {a b : V} → (a ⟶ b) → E)
    (paths : I → Quiver.Path s t) (H : I → Finset E)
    (hsimple : ∀ i, (t :: (paths i).toList).Nodup)
    (hinjective : Function.Injective paths)
    (hcomplete : ∀ q : Quiver.Path s t, (t :: q.toList).Nodup → ∃ i, paths i = q)
    (hedgeDistinct : ∀ i, (edgeLabels label (paths i)).Nodup)
    (hH : ∀ i, H i = (edgeLabels label (paths i)).toFinset)
    (p : E → ℝ) (hp : ∀ e ∈ usedEdges H, 0 ≤ p e ∧ p e ≤ 1)
    (μ : PMF (Finset E))
    (hindependent : ∀ A, μ A = if A ⊆ usedEdges H then
      ENNReal.ofReal (patternWeight p (usedEdges H) A) else 0) :
    let Z := edgeProduct H p (usedEdges H)
    let pk := fun k => ((μ.map (shortestCount H)) k).toReal
    (∀ i, (H i).card = (paths i).length) ∧
    (∀ A, presentPaths H A = ∅ → shortestCount H A = 0) ∧
    (usedEdges H).powerset.card = 2 ^ (usedEdges H).card ∧
    (∀ F ⊆ usedEdges H, edgeProduct H p F =
      ∑ A ∈ F.powerset, MvPolynomial.monomial (pathExponent H A) (patternWeight p F A)) ∧
    (∀ A ⊆ usedEdges H, ∀ ℓ, collapsedExponent H (pathExponent H A) ℓ =
      ((presentPaths H A).filter (fun i => (H i).card = ℓ)).card) ∧
    (∀ A ⊆ usedEdges H,
      selectedCount (collapsedExponent H (pathExponent H A)) = shortestCount H A) ∧
    select (collapse H Z) =
      ∑ k ∈ Finset.range (maxCount H + 1), Polynomial.monomial k (pk k) ∧
    (∀ k, (select (collapse H Z)).coeff k = pk k) ∧
    (∫ A, (shortestCount H A : ℝ) ∂μ.toMeasure) =
      ∑ k ∈ Finset.range (maxCount H + 1), (k : ℝ) * pk k ∧
    ((∃ A ⊆ usedEdges H, shortestCount H A = maxCount H) ∧
      ∀ A ⊆ usedEdges H, shortestCount H A ≤ maxCount H) ∧
    (∀ F ⊆ usedEdges H, ∀ i, H i ⊆ F →
      collapseAt H i Z = collapseAt H i (edgeProduct H p F) *
        MvPolynomial.rename Sum.inl (edgeProduct H p (usedEdges H \ F))) ∧
    (∀ F ⊆ usedEdges H, ∀ k, (∀ i, (H i).card ≤ k → H i ⊆ F) →
      let P := eligiblePart H k (edgeProduct H p F)
      select (collapse H P) =
        select (collapse H (P * edgeProduct H p (usedEdges H \ F))))

end

end WantedExt.Biology.ShortestPathCountWanted
