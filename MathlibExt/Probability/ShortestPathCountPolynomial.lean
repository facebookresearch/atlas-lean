/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.ProductBondPercolation
public import Mathlib.Combinatorics.SimpleGraph.Walk.Counting
public import Mathlib.Algebra.MvPolynomial.Basic
public import Mathlib.Algebra.MonoidAlgebra.Module
public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Probability.ProbabilityMassFunction.Constructions
public import Mathlib.Probability.ProbabilityMassFunction.Integrals

/-!
# Counting shortest paths under independent edge failures

In a finite simple undirected graph, each edge is independently retained with its own real
probability in $[0,1]$. Multiplying one multivariate polynomial per edge records shared edges
without treating paths as independent. On each exponent vector, keep the complete paths and
count those of minimum length, returning zero when none survives. Extending this operation
linearly gives the probability generating polynomial of the shortest-path count.

Source: Ren, Ay and Kahveci, *Shortest path counting in probabilistic biological networks*
(2018), equations (1)–(8) and Theorem 1, <https://doi.org/10.1186/s12859-018-2480-z>.
-/

@[expose] public section

namespace MathlibExt.Probability.ShortestPathCount

open SimpleGraph
open scoped BigOperators

variable {V : Type*} (G : SimpleGraph V) (s t : V)

/-- The graph on the original vertices retaining exactly the ambient edges whose bit is true. -/
def realized [DecidableEq V] [DecidableRel G.Adj] (ω : G.edgeSet → Bool) : SimpleGraph V :=
  ProductBondPercolation.openSubgraph G fun e => if h : e ∈ G.edgeSet then ω ⟨e, h⟩ else false

instance [DecidableEq V] [DecidableRel G.Adj] (ω : G.edgeSet → Bool) :
    DecidableRel (realized G ω).Adj := fun a b =>
  inferInstanceAs (Decidable (((if h : s(a, b) ∈ G.edgeSet then ω ⟨s(a, b), h⟩ else false) = true ∧
    a ≠ b) ∧ G.Adj a b))

variable [DecidableEq V] [DecidableRel G.Adj]

theorem mem_realized (ω : G.edgeSet → Bool) (e : G.edgeSet) :
    e.val ∈ (realized G ω).edgeSet ↔ ω e = true := by
  simp [realized, ProductBondPercolation.openSubgraph, SimpleGraph.edgeSet_inf,
    e.property, G.not_isDiag_of_mem_edgeSet e.property]

/-- Paths in an edge realization correspond bijectively to ambient simple paths whose edges
all belong to the realization. The underlying ordered walk is transferred, not re-routed. -/
def pathEquiv (ω : G.edgeSet → Bool) : (realized G ω).Path s t ≃
    {h : G.Path s t // ∀ e ∈ h.val.edges, e ∈ (realized G ω).edgeSet} where
  toFun h := by
    let w := h.val.transfer G (fun e he =>
      SimpleGraph.edgeSet_mono (ProductBondPercolation.openSubgraph_le G _)
        (h.val.edges_subset_edgeSet he))
    exact ⟨⟨w, h.property.transfer _⟩, by simpa [w] using h.val.edges_subset_edgeSet⟩
  invFun h := ⟨h.val.val.transfer _ h.property, h.val.property.transfer _⟩
  left_inv h := by apply Subtype.ext; simp [Walk.transfer_self]
  right_inv h := by apply Subtype.ext; apply Subtype.ext; simp [Walk.transfer_self]

theorem pathEquiv_length (ω : G.edgeSet → Bool) (h : (realized G ω).Path s t) :
    ((pathEquiv G s t ω h).val.val).length = h.val.length := Walk.length_transfer ..

theorem pathEquiv_edges (ω : G.edgeSet → Bool) (h : (realized G ω).Path s t) :
    ((pathEquiv G s t ω h).val.val).edges = h.val.edges := Walk.edges_transfer ..

/-- Multiplicity of the least length in a finite multiset of natural lengths, zero if empty. -/
def leastMultiplicity (L : Multiset ℕ) : ℕ :=
  if h : L.toFinset.Nonempty then L.count (L.toFinset.min' h) else 0

variable [Fintype V]

/-- For vertices of a finite undirected simple graph, count its simple paths of minimum length.
Disconnected vertices have count zero; from a vertex to itself the empty path counts once. -/
def shortestCount : ℕ :=
  leastMultiplicity ((Finset.univ : Finset (G.Path s t)).val.map fun h => h.val.length)

theorem shortestCount_of_not_reachable (h : ¬G.Reachable s t) : shortestCount G s t = 0 := by
  have : IsEmpty (G.Path s t) := ⟨fun p => h ⟨p.val⟩⟩
  simp [shortestCount, leastMultiplicity]

theorem shortestCount_self : shortestCount G s s = 1 := by
  have huniv : (Finset.univ : Finset (G.Path s s)) = {SimpleGraph.Path.nil} := by
    ext x
    simp [SimpleGraph.Path.loop_eq x]
  simp [shortestCount, huniv, leastMultiplicity, SimpleGraph.Path.nil]

/-- In a finite graph, one open edge contributes one unit to each ambient simple path using it. -/
noncomputable def incidence (e : G.edgeSet) : G.Path s t →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm (fun h => if e.val ∈ h.val.edges then 1 else 0)

/-- In a finite simple graph with fixed endpoints, the coordinate of each ambient simple path
between them is the number of its edges retained by the configuration. -/
noncomputable def exponents (ω : G.edgeSet → Bool) : G.Path s t →₀ ℕ :=
  ∑ e, if ω e then incidence G s t e else 0

private theorem full_card (h : G.Path s t) :
    (Finset.univ.filter fun e : G.edgeSet => e.val ∈ h.val.edges).card = h.val.length := by
  let E := Finset.univ.filter fun e : G.edgeSet => e.val ∈ h.val.edges
  have eqn : E.map (Function.Embedding.subtype (· ∈ G.edgeSet)) = h.val.edges.toFinset := by
    ext e
    simp only [E, Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
      Function.Embedding.subtype_apply, List.mem_toFinset]
    exact ⟨fun ⟨a, ha, he⟩ => he ▸ ha, fun he => ⟨⟨e, h.val.edges_subset_edgeSet he⟩, he, rfl⟩⟩
  rw [← h.val.length_edges, ← List.toFinset_card_of_nodup h.isTrail.edges_nodup, ← eqn,
    Finset.card_map]

theorem complete_iff (ω : G.edgeSet → Bool) (h : G.Path s t) :
    exponents G s t ω h = h.val.length ↔ ∀ e ∈ h.val.edges, e ∈ (realized G ω).edgeSet := by
  let E := Finset.univ.filter fun e : G.edgeSet => e.val ∈ h.val.edges
  have val : exponents G s t ω h = (E.filter fun e => ω e = true).card := by
    rw [exponents, Finsupp.finsetSum_apply]
    trans ∑ e ∈ E, if ω e then 1 else 0
    swap
    · exact Finset.sum_boole (R := ℕ) _ _
    unfold E
    rw [Finset.sum_filter]
    apply Finset.sum_congr rfl
    intro e _
    cases ω e <;> by_cases he : e.val ∈ h.val.edges <;> simp [incidence, he]
  rw [val, ← full_card G s t h, Finset.card_filter_eq_iff]
  constructor
  · intro hall e he
    let a : G.edgeSet := ⟨e, h.val.edges_subset_edgeSet he⟩
    exact (mem_realized G ω a).2 (hall a (by simp [E, a, he]))
  · intro hall e he
    exact (mem_realized G ω e).1 (hall e ((Finset.mem_filter.mp he).2))

/-- For an exponent vector indexed by the simple paths between two vertices of a finite graph,
group paths whose exponent equals their length by that length. Return the multiplicity of the
least such length, or zero if no path is complete. -/
def selected (a : G.Path s t →₀ ℕ) : ℕ :=
  leastMultiplicity ((Finset.univ.filter fun h : G.Path s t => a h = h.val.length).val.map
    fun h => h.val.length)

theorem selected_exponents (ω : G.edgeSet → Bool) :
    selected G s t (exponents G s t ω) = shortestCount (realized G ω) s t := by
  let f := (pathEquiv G s t ω).toEmbedding.trans (Function.Embedding.subtype _)
  have allPaths : (Finset.univ.filter fun h : G.Path s t => exponents G s t ω h = h.val.length) =
      Finset.univ.map f := by
    ext h
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, complete_iff, Finset.mem_map]
    constructor
    · intro hh
      exact ⟨(pathEquiv G s t ω).symm ⟨h, hh⟩, congrArg Subtype.val
        ((pathEquiv G s t ω).apply_symm_apply ⟨h, hh⟩)⟩
    · rintro ⟨p, rfl⟩
      exact (pathEquiv G s t ω p).property
  unfold selected shortestCount
  rw [allPaths, Finset.map_val, Multiset.map_map]
  exact congrArg leastMultiplicity (Multiset.map_congr rfl fun p _ => pathEquiv_length G s t ω p)

/-- Product of a finite graph's selected edge weights. For independent edges with retention
probabilities in $[0,1]$, this is the mass of the specified bit configuration. -/
noncomputable def weight (p : G.edgeSet → ℝ) (ω : G.edgeSet → Bool) : ℝ :=
  ∏ e, if ω e then p e else 1 - p e

theorem sum_weight (p : G.edgeSet → ℝ) : ∑ ω, weight G p ω = 1 := by
  unfold weight
  rw [← Fintype.prod_sum (fun e (b : Bool) => if b then p e else 1 - p e)]
  simp

omit [DecidableEq V] in
theorem weight_nonneg (p : G.edgeSet → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1)
    (ω : G.edgeSet → Bool) : 0 ≤ weight G p ω := by
  apply Finset.prod_nonneg
  intro e _
  split
  · exact (hp e).1
  · exact sub_nonneg.mpr (hp e).2

/-- Probability mass function on the edge bits of a finite graph. The bits are chosen
independently, with respective real retention probabilities in $[0,1]$; configurations of
mass zero are allowed. -/
noncomputable def edgeLaw (p : G.edgeSet → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1) :
    PMF (G.edgeSet → Bool) :=
  PMF.ofFintype (fun ω => ENNReal.ofReal (weight G p ω)) (by
    rw [← ENNReal.ofReal_sum_of_nonneg fun ω _ => weight_nonneg G p hp ω, sum_weight,
      ENNReal.ofReal_one])

/-- A finite graph edge contributes its closed weight as a constant and its open weight
times the product of one variable per incident simple path. The real weights need not be
probabilities for this algebraic definition. -/
noncomputable def edgeFactor (p : G.edgeSet → ℝ) (e : G.edgeSet) : MvPolynomial (G.Path s t) ℝ :=
  MvPolynomial.C (1 - p e) + MvPolynomial.C (p e) *
    ∏ h ∈ Finset.univ.filter (fun h : G.Path s t => e.val ∈ h.val.edges), MvPolynomial.X h

private theorem edgeFactor_monomial (p : G.edgeSet → ℝ) (e : G.edgeSet) :
    edgeFactor G s t p e = MvPolynomial.monomial 0 (1 - p e) +
      MvPolynomial.monomial (incidence G s t e) (p e) := by
  classical
  unfold edgeFactor
  congr 1
  let S := Finset.univ.filter fun h : G.Path s t => e.val ∈ h.val.edges
  have hinc : (∑ h ∈ S, Finsupp.single h 1) = incidence G s t e := by
    ext a
    simp [Finsupp.finsetSum_apply, Finsupp.single_apply, incidence, S]
  change MvPolynomial.C _ * (∏ h ∈ S, MvPolynomial.monomial (Finsupp.single h 1) (1 : ℝ)) = _
  rw [← MvPolynomial.monomial_sum_one, hinc, MvPolynomial.C_mul_monomial, mul_one]

theorem edgeFactor_of_irrelevant (p : G.edgeSet → ℝ) (e : G.edgeSet)
    (he : ∀ h : G.Path s t, e.val ∉ h.val.edges) : edgeFactor G s t p e = 1 := by
  simp [edgeFactor, he]

/-- Product of the path-incidence factors over all edges of a finite undirected simple graph,
with one indeterminate for each ambient simple path between the chosen vertices. -/
noncomputable def incidenceProduct (p : G.edgeSet → ℝ) : MvPolynomial (G.Path s t) ℝ :=
  ∏ e, edgeFactor G s t p e

/-- In a finite simple graph with real edge weights, expansion of the incidence product is a
sum over edge configurations. Different configurations can contribute to the same monomial. -/
theorem incidenceProduct_expansion (p : G.edgeSet → ℝ) : incidenceProduct G s t p =
    ∑ ω, MvPolynomial.monomial (exponents G s t ω) (weight G p ω) := by
  let a := fun e (b : Bool) => if b then incidence G s t e else 0
  let c := fun e (b : Bool) => if b then p e else 1 - p e
  calc
    _ = ∏ e, ∑ b : Bool, MvPolynomial.monomial (a e b) (c e b) := by
      apply Finset.prod_congr rfl
      intro e _
      simp [edgeFactor_monomial, a, c, add_comm]
    _ = _ := by
      rw [Fintype.prod_sum]
      exact Finset.sum_congr rfl fun ω _ =>
        (MvPolynomial.monomial_sum_prod Finset.univ (fun e => a e (ω e)) (fun e => c e (ω e))).symm

/-- The coefficient-linear map on path-indexed polynomials of a finite graph sending a monomial
to the power indexed by the number of shortest complete paths in its exponent vector. -/
noncomputable def fold : MvPolynomial (G.Path s t) ℝ →ₗ[ℝ] Polynomial ℝ :=
  AddMonoidAlgebra.mapDomainLinearMap ℝ ℝ (selected G s t)

/-- Multiply the edge-incidence factors of a finite graph, then fold their exponent vectors.
For independent edge retention with real probabilities in $[0,1]$, the result generates the
count of shortest simple paths in the realized graph, including zero for disconnected vertices. -/
noncomputable def countPGF (p : G.edgeSet → ℝ) : Polynomial ℝ :=
  fold G s t (incidenceProduct G s t p)

theorem countPGF_expansion (p : G.edgeSet → ℝ) : countPGF G s t p =
    ∑ ω, Polynomial.monomial (shortestCount (realized G ω) s t) (weight G p ω) := by
  rw [countPGF, incidenceProduct_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  rw [← selected_exponents]
  exact AddMonoidAlgebra.mapDomainLinearMap_single ..

/-- For a finite simple graph with independent edges of real retention probabilities in
$[0,1]$, the coefficient at $k$ equals the probability of exactly $k$ shortest paths in the
realized graph. Disconnection contributes at zero, not to a conditional distribution. -/
theorem coeff_countPGF (p : G.edgeSet → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1) (k : ℕ) :
    (countPGF G s t p).coeff k =
      (((edgeLaw G p hp).map (fun ω => shortestCount (realized G ω) s t)) k).toReal := by
  classical
  rw [countPGF_expansion, PMF.map_apply, tsum_fintype, ENNReal.toReal_sum]
  · simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_monomial, Finsupp.single_apply]
    apply Finset.sum_congr rfl
    intro ω _
    by_cases h : shortestCount (realized G ω) s t = k
    · simp [h, edgeLaw, ENNReal.toReal_ofReal (weight_nonneg G p hp ω)]
    · simp [h, Ne.symm h]
  · intro ω _
    split <;> simp [edgeLaw]

/-- For any real edge weights on a finite simple graph the coefficients sum to one, since each
pair of complementary weights sums to one. This identity alone does not imply nonnegativity. -/
theorem sum_coeff_countPGF (p : G.edgeSet → ℝ) :
    ∑ k ∈ (countPGF G s t p).support, (countPGF G s t p).coeff k = 1 := by
  have hev : (countPGF G s t p).eval 1 = 1 := by
    rw [countPGF_expansion, Polynomial.eval_finsetSum]
    simpa [Polynomial.eval_monomial] using sum_weight G p
  simpa [Polynomial.eval_eq_sum, Polynomial.sum_def] using hev

open MeasureTheory in
/-- For independent retention of the edges of a finite simple graph with real probabilities
in $[0,1]$, the unconditional expected number of shortest simple paths is the sum of each
possible count times its coefficient in the folded incidence polynomial. -/
theorem expected_shortestCount (p : G.edgeSet → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1) :
    (∫ ω, (shortestCount (realized G ω) s t : ℝ) ∂(edgeLaw G p hp).toMeasure) =
      ∑ k ∈ (countPGF G s t p).support, (k : ℝ) * (countPGF G s t p).coeff k := by
  let L : Polynomial ℝ →ₗ[ℝ] ℝ := Polynomial.lsum (fun n => LinearMap.mulLeft ℝ (n : ℝ))
  change _ = L (countPGF G s t p)
  rw [PMF.integral_eq_sum, countPGF_expansion, map_sum]
  apply Finset.sum_congr rfl
  intro ω _
  simp [L, Polynomial.lsum_apply, Polynomial.sum_monomial_index, edgeLaw,
    ENNReal.toReal_ofReal (weight_nonneg G p hp ω), mul_comm]

/-- Largest multiplicity of any length among all ambient simple paths between the specified
vertices of a finite graph, or zero when there are none. This is a bound, not an assertion
that a realization attains it. -/
def layerBound : ℕ :=
  let L := (Finset.univ : Finset (G.Path s t)).val.map fun h => h.val.length
  L.toFinset.sup fun r => L.count r

theorem shortestCount_le_layerBound (ω : G.edgeSet → Bool) :
    shortestCount (realized G ω) s t ≤ layerBound G s t := by
  rw [← selected_exponents]
  let a := exponents G s t ω
  let len := fun h : G.Path s t => h.val.length
  let S := Finset.univ.filter fun h : G.Path s t => a h = len h
  let L := S.val.map len
  let U := (Finset.univ : Finset (G.Path s t)).val.map len
  have hsub : L ≤ U := Multiset.map_le_map (Finset.val_le_iff.mpr (Finset.filter_subset _ _))
  change leastMultiplicity L ≤ U.toFinset.sup (fun r => U.count r)
  unfold leastMultiplicity
  split
  · rename_i h
    let r := L.toFinset.min' h
    have hr : r ∈ U.toFinset := Multiset.mem_toFinset.mpr (Multiset.mem_of_le hsub
      (Multiset.mem_toFinset.mp (L.toFinset.min'_mem h)))
    exact (Multiset.count_le_of_le r hsub).trans (Finset.le_sup (f := fun i => U.count i) hr)
  · exact Nat.zero_le _

/-- Under independent real edge probabilities in $[0,1]$ on a finite graph, fixing the bits of
any subset of edges has mass equal to the product of just their selected weights. Every free
edge, including one with deterministic state, is summed out. -/
theorem cylinder_mass (p : G.edgeSet → ℝ) (hp : ∀ e, p e ∈ Set.Icc 0 1)
    (S : Finset G.edgeSet) (b : G.edgeSet → Bool) :
    ∑ ω : G.edgeSet → Bool, (if ∀ e ∈ S, ω e = b e then ((edgeLaw G p hp) ω).toReal else 0) =
      ∏ e ∈ S, if b e then p e else 1 - p e := by
  let c := fun e (v : Bool) => if v then p e else 1 - p e
  let f := fun e (v : Bool) => if e ∈ S ∧ v ≠ b e then 0 else c e v
  trans ∑ ω : G.edgeSet → Bool, ∏ e, f e (ω e)
  · apply Finset.sum_congr rfl
    intro ω _
    by_cases h : ∀ e ∈ S, ω e = b e
    · simp only [ite_eq_left h, edgeLaw, PMF.ofFintype_apply,
        ENNReal.toReal_ofReal (weight_nonneg G p hp ω)]
      apply Finset.prod_congr rfl
      intro e _
      have hn : ¬(e ∈ S ∧ ω e ≠ b e) := fun hh => hh.2 (h e hh.1)
      simp [f, c, hn]
    · obtain ⟨e, he, hne⟩ := not_forall.mp h |>.imp (fun _ hi => not_imp.mp hi)
      rw [ite_eq_right h, Finset.prod_eq_zero (Finset.mem_univ e) (by simp [f, he, hne])]
  · rw [← Fintype.prod_sum f]
    trans ∏ e, if e ∈ S then c e (b e) else 1
    · apply Finset.prod_congr rfl
      intro e _
      by_cases he : e ∈ S <;> cases hb : b e <;> simp [f, c, he, hb]
    · simp [c]

end MathlibExt.Probability.ShortestPathCount
