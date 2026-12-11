/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Neuroscience.ConnectomeLaplacian
public import Mathlib.Combinatorics.SimpleGraph.Metric
public import Mathlib.Topology.UnitInterval
public import MathlibExt.Probability.FiniteTransport
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith

/-!
# Ollivier–Ricci curvature of a weighted connectome

Connection strengths determine the random walk, not the cost of moving mass: each hop
costs one, irrespective of its weight. The finite transport problem uses nonnegative
coupling matrices with the two walk laws as their prescribed row and column sums.
The walk of Farooq et al. is the zero-idleness case. Isolated regions need no transition
law to define either node curvature: their two sums over incident edges are empty.
-/

@[expose] public section

namespace Connectome

open MathlibExt.Probability.FiniteTransport
open WeightedGraphSignal (degree)
open scoped BigOperators

/-- A structural connectome on a type of regions `V` is given by a symmetric real matrix of
nonnegative connection strengths with zero diagonal. Edges join regions of positive strength;
isolated regions are allowed. No upper bound on the weights is imposed.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, “Ollivier–Ricci
curvature”, after (9), <https://doi.org/10.1038/s41467-019-12915-x>. -/
structure Weights (V : Type*) where
  /-- Real matrix of connection strengths. Sources: Farooq et al., Methods, after (9),
  <https://doi.org/10.1038/s41467-019-12915-x>. -/
  weight : Matrix V V ℝ
  /-- Reversing a connection preserves its strength. Sources: Farooq et al., Methods, after (9),
  <https://doi.org/10.1038/s41467-019-12915-x>. -/
  symmetric : weight.IsSymm
  /-- Every connection strength is nonnegative. Sources: Farooq et al., Methods, after (9),
  <https://doi.org/10.1038/s41467-019-12915-x>. -/
  nonneg : ∀ x y, 0 ≤ weight x y
  /-- There are no self-connections. Sources: Farooq et al., Methods, after (9),
  <https://doi.org/10.1038/s41467-019-12915-x> (simple-graph convention). -/
  loopless : ∀ x, weight x x = 0

namespace Weights

/-- On a finite loopless connectome with symmetric nonnegative weights, adjacency in the
positive-weight graph is equivalent to strictly positive connection strength.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x>; the support criterion is derived here. -/
theorem adj_iff_pos {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    {x y : V} : (posWeightGraph C.weight).Adj x y ↔ 0 < C.weight x y := by
  rw [posWeightGraph, EndpointMapMultigraph.underlyingGraph_adj]
  constructor
  · rintro ⟨-, ⟨⟨u, v⟩, huv⟩, h⟩
    rcases h with ⟨hu, hv⟩ | ⟨hu, hv⟩
    · subst x
      subst y
      exact huv
    · subst x
      subst y
      exact (C.symmetric.apply v u) ▸ huv
  · intro h
    refine ⟨?_, ⟨(x, y), h⟩, Or.inl ⟨rfl, rfl⟩⟩
    rintro rfl
    exact (C.loopless x).not_gt h

/-- In a finite symmetric nonnegative loopless connectome, the strength (row sum) at
an endpoint of an edge is strictly positive.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x>; positivity is derived here. -/
theorem strength_pos {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    {x y : V} (h : (posWeightGraph C.weight).Adj x y) : 0 < degree C.weight x :=
  (C.adj_iff_pos.mp h).trans_le
    (Finset.single_le_sum (fun z _ => C.nonneg x z) (Finset.mem_univ y))

/-- At a region `x` of positive total strength `dₓ = ∑ y, wₓᵧ` in a finite symmetric,
nonnegative, loopless connectome, the one-step neighbor law is the probability vector
`pₓ(y) = wₓᵧ / dₓ`. It is zero off the neighbors, including at `x` itself.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x>. -/
noncomputable def neighborLaw {V : Type*} [Fintype V] (C : Weights V)
    (x : V) (hx : 0 < degree C.weight x) :
    {p : V → ℝ // IsDist p} :=
  ⟨fun y => C.weight x y / degree C.weight x,
    fun y => div_nonneg (C.nonneg x y) hx.le, by
      rw [← Finset.sum_div]
      exact div_self hx.ne'⟩

/-- For a finite symmetric nonnegative loopless connectome, `0 ≤ α ≤ 1`, and a region `x`
of positive total strength, the lazy step law assigns `α δₓ(y) + (1−α) pₓ(y)` to `y`,
where `pₓ(y) = wₓᵧ / ∑ z, wₓ𝓏`. It has nonnegative entries and total mass one.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x> (the non-lazy law). The mixture with a point
mass is the weighted extension here of the α-lazy walk in arXiv:2403.04110v1, §2. -/
noncomputable def stepLaw {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x : V) (hx : 0 < degree C.weight x) :
    {p : V → ℝ // IsDist p} := by
  let p := C.neighborLaw x hx
  refine ⟨fun y => (if y = x then (α : ℝ) else 0) + (1 - α) * p.val y, ?_, ?_⟩
  · intro y
    exact add_nonneg (by split <;> first | exact α.property.1 | exact le_rfl)
      (mul_nonneg (sub_nonneg.mpr α.property.2) (p.property.1 y))
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum, p.property.2, mul_one]
    simp

/-- In a finite symmetric nonnegative loopless connectome, the step law at any
positive-strength region sums to one for every idleness `0 ≤ α ≤ 1`.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x> (α = 0); normalization for `0 ≤ α ≤ 1`
is derived here. -/
theorem sum_stepLaw {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x : V) (hx : 0 < degree C.weight x) :
    ∑ y, (C.stepLaw α x hx).val y = 1 := (C.stepLaw α x hx).property.2

/-- In a finite symmetric nonnegative loopless connectome, zero idleness at a region of
positive strength gives exactly the weight-proportional neighbor law.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x>; the specialization is derived here. -/
@[simp] theorem stepLaw_zero {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (x : V) (hx : 0 < degree C.weight x) :
    C.stepLaw 0 x hx = C.neighborLaw x hx := by
  apply Subtype.ext
  funext y
  simp [stepLaw]

/-- For regions `x,y` of positive strength in a finite symmetric nonnegative loopless connectome
and `0 ≤ α ≤ 1`, minimize `∑ u, ∑ v, πᵤᵥ d(u,v)` over nonnegative matrices with row sums the
α-lazy law at `x` and column sums the α-lazy law at `y`. Here `d` is unweighted shortest-path
length, not inverse connection strength. For regions in the same component this is their
walk laws' 1-Wasserstein distance; across components `SimpleGraph.dist` is totalized to zero
on unreachable pairs and the value is not a metric between components.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3) and (9),
<https://doi.org/10.1038/s41467-019-12915-x>; `α = 0` is the walk in that paper. -/
noncomputable def stepDistance {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x y : V)
    (hx : 0 < degree C.weight x) (hy : 0 < degree C.weight y) : ℝ :=
  earthmover (fun u v => ((posWeightGraph C.weight).dist u v : ℝ))
    (C.stepLaw α x hx) (C.stepLaw α y hy)

private theorem compact_plans {V : Type*} [Fintype V]
    (p q : {r : V → ℝ // IsDist r}) :
    IsCompact {π : V → V → ℝ | IsCoupling p.val q.val π} := by
  let rows : (V → V → ℝ) → V → ℝ := fun π u => ∑ v, π u v
  let cols : (V → V → ℝ) → V → ℝ := fun π v => ∑ u, π u v
  have he : {π : V → V → ℝ | IsCoupling p.val q.val π} =
      Set.Ici 0 ∩ ({π | rows π = p.val} ∩ {π | cols π = q.val}) := by
    ext π
    simp only [IsCoupling, Set.mem_ofPred_eq, Set.mem_inter_iff, Set.mem_Ici,
      funext_iff, rows, cols]
    rfl
  apply (isCompact_Icc (a := (0 : V → V → ℝ)) (b := 1)).of_isClosed_subset
  · rw [he]
    exact isClosed_Ici.inter ((isClosed_eq (by dsimp [rows]; fun_prop) continuous_const).inter
      (isClosed_eq (by dsimp [cols]; fun_prop) continuous_const))
  · intro π hπ
    refine ⟨hπ.1, fun u v => ?_⟩
    calc π u v ≤ ∑ j, π u j :=
          Finset.single_le_sum (fun j _ => hπ.1 u j) (Finset.mem_univ v)
      _ = p.val u := hπ.2.1 u
      _ ≤ ∑ i, p.val i := Finset.single_le_sum (fun i _ => p.property.1 i) (Finset.mem_univ u)
      _ = 1 := p.property.2

/-- For any two probability vectors `p,q` (nonnegative entries summing to one) on the same
finite type and any real cost matrix `d`, there is a nonnegative plan with row sums `p` and
column sums `q` whose cost `∑ u, ∑ v, π u v * d u v` equals the infimum over all such plans.
For a metric cost this is the minimum defining the 1-Wasserstein distance. Neither symmetry
nor nonnegativity of the cost matrix is needed for attainment itself.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3),
<https://doi.org/10.1038/s41467-019-12915-x>; attainment for arbitrary real costs is
proved here by compactness of the finite coupling polytope. -/
theorem exists_optimalPlan_general {V : Type*} [Fintype V] (d : V → V → ℝ)
    (p q : {r : V → ℝ // IsDist r}) :
    ∃ π, IsCoupling p.val q.val π ∧ transportCost d π = earthmover d p q := by
  have hc : Continuous (transportCost d) := by
    change Continuous (fun π : V → V → ℝ => ∑ u, ∑ v, π u v * d u v)
    fun_prop
  obtain ⟨π, hπ, hmin⟩ := (compact_plans p q).exists_isMinOn
    ⟨_, isCoupling_mul p.property q.property⟩ hc.continuousOn
  exact ⟨π, hπ, le_antisymm (le_earthmover (isMinOn_iff.mp hmin)) (earthmover_le_transportCost hπ)⟩

/-- In a finite symmetric nonnegative loopless connectome, with `0 ≤ α ≤ 1` and positive
strength at `x` and `y`, a nonnegative matrix with the prescribed α-lazy marginals attains
the hop transport value. The hop cost is totalized to zero for unreachable pairs.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3),
<https://doi.org/10.1038/s41467-019-12915-x>; attainment for the finite program is proved here. -/
theorem exists_optimalPlan {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x y : V)
    (hx : 0 < degree C.weight x) (hy : 0 < degree C.weight y) :
    ∃ π, IsCoupling (C.stepLaw α x hx).val (C.stepLaw α y hy).val π ∧
      transportCost (fun u v => ((posWeightGraph C.weight).dist u v : ℝ)) π =
        C.stepDistance α x y hx hy :=
  exists_optimalPlan_general _ (C.stepLaw α x hx) (C.stepLaw α y hy)

/-- For a finite symmetric nonnegative loopless connectome, `0 ≤ α ≤ 1` and regions `x,y` of
positive strength, the α-lazy hop transport value is nonnegative, even with the zero-cost
convention for unreachable pairs.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3),
<https://doi.org/10.1038/s41467-019-12915-x>; this bound is derived here. -/
theorem stepDistance_nonneg {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x y : V)
    (hx : 0 < degree C.weight x) (hy : 0 < degree C.weight y) :
    0 ≤ C.stepDistance α x y hx hy :=
  le_earthmover fun _ hπ => Finset.sum_nonneg fun u _ => Finset.sum_nonneg fun v _ =>
    mul_nonneg (hπ.1 u v) (Nat.cast_nonneg _)

/-- For a finite symmetric nonnegative loopless connectome, `0 ≤ α ≤ 1` and regions `x,y` of
positive strength, exchanging the two walk laws preserves the hop transport value, including
with the zero-cost convention for unreachable pairs.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3),
<https://doi.org/10.1038/s41467-019-12915-x>; symmetry follows here by transposing a plan. -/
theorem stepDistance_comm {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) (x y : V)
    (hx : 0 < degree C.weight x) (hy : 0 < degree C.weight y) :
    C.stepDistance α x y hx hy = C.stepDistance α y x hy hx := by
  suffices h : ∀ (p q : {r : V → ℝ // IsDist r}),
      earthmover (fun u v => ((posWeightGraph C.weight).dist u v : ℝ)) p q ≤
        earthmover (fun u v => ((posWeightGraph C.weight).dist u v : ℝ)) q p
      from le_antisymm (h _ _) (h _ _)
  intro p q
  apply le_earthmover
  intro π hπ
  have ht : IsCoupling p.val q.val (fun u v => π v u) :=
    ⟨fun u v => hπ.1 v u, hπ.2.2, hπ.2.1⟩
  refine (earthmover_le_transportCost ht).trans_eq ?_
  unfold transportCost
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => by
    change π u v * ((posWeightGraph C.weight).dist v u : ℝ) = _
    rw [SimpleGraph.dist_comm (u := v) (v := u)]

/-- In a finite loopless connectome with symmetric nonnegative weights, a region at positive
hop distance from another region has positive total connection strength.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, after (9),
<https://doi.org/10.1038/s41467-019-12915-x>; this follows from the first edge of a walk. -/
theorem strength_of_hops {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    {x y : V} (h : 0 < (posWeightGraph C.weight).dist x y) : 0 < degree C.weight x := by
  obtain ⟨p⟩ := (SimpleGraph.dist_ne_zero_iff_ne_and_reachable.mp h.ne').2
  cases p with
  | nil => simp at h
  | cons ha _ => exact C.strength_pos ha

/-- For distinct reachable regions `x,y` of a finite symmetric nonnegative loopless connectome
and `0 ≤ α ≤ 1`, the coarse Ricci curvature is `1 − W₁(pₓ,pᵧ)/d(x,y)` for the α-lazy laws
and hop distance `d`. Positive hop distance expresses precisely distinctness and reachability;
it ensures the laws exist and excludes division by zero. The regions need not be adjacent.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (9),
<https://doi.org/10.1038/s41467-019-12915-x> (α = 0; idleness is an extension). -/
noncomputable def pairCurvature {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : 0 < (posWeightGraph C.weight).dist x y) : ℝ :=
  1 - C.stepDistance α x y (C.strength_of_hops h)
    (C.strength_of_hops (y := x) (by rwa [SimpleGraph.dist_comm (u := y) (v := x)])) /
      (posWeightGraph C.weight).dist x y

/-- For a finite symmetric nonnegative loopless connectome, `0 ≤ α ≤ 1` and an edge `x ∼ y`,
its Ollivier–Ricci curvature is `1 − W₁(pₓ,pᵧ)/d(x,y)` for the α-lazy walk laws and the hop
distance. The edge ensures positive endpoint strengths and `d(x,y) = 1`.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (9),
<https://doi.org/10.1038/s41467-019-12915-x> (α = 0; idleness is an extension). -/
noncomputable def edgeCurvature {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : (posWeightGraph C.weight).Adj x y) : ℝ :=
  C.pairCurvature α (x := x) (y := y) (by rw [SimpleGraph.dist_eq_one_iff_adj.mpr h]; decide)

/-- In a finite symmetric nonnegative loopless connectome, for every edge and `0 ≤ α ≤ 1`,
reversing the edge leaves its Ollivier–Ricci curvature unchanged.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (9),
<https://doi.org/10.1038/s41467-019-12915-x>; edge symmetry is derived here. -/
theorem edgeCurvature_comm {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : (posWeightGraph C.weight).Adj x y) :
    C.edgeCurvature α h = C.edgeCurvature α h.symm := by
  unfold edgeCurvature pairCurvature
  rw [C.stepDistance_comm α x y, SimpleGraph.dist_comm (u := x) (v := y)]

private theorem step_local {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x : V} (hx : 0 < degree C.weight x) {u : V}
    (hu : (C.stepLaw α x hx).val u ≠ 0) : u = x ∨ (posWeightGraph C.weight).Adj x u := by
  by_contra! hn
  have hz := le_antisymm (le_of_not_gt (mt C.adj_iff_pos.mpr hn.2)) (C.nonneg x u)
  exact hu (by simp [stepLaw, neighborLaw, hn.1, hz])

private theorem hops_le_three {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    {u x y v : V} (h : (posWeightGraph C.weight).Adj x y)
    (hu : u = x ∨ (posWeightGraph C.weight).Adj x u)
    (hv : v = y ∨ (posWeightGraph C.weight).Adj y v) : (posWeightGraph C.weight).dist u v ≤ 3 := by
  have left : (posWeightGraph C.weight).Reachable u x ∧ (posWeightGraph C.weight).dist u x ≤ 1 := by
    rcases hu with rfl | ha
    · exact ⟨.refl _, by simp⟩
    · exact ⟨ha.symm.reachable, (SimpleGraph.dist_eq_one_iff_adj.mpr ha.symm).le⟩
  have right : (posWeightGraph C.weight).dist y v ≤ 1 := by
    rcases hv with rfl | ha
    · simp
    · exact (SimpleGraph.dist_eq_one_iff_adj.mpr ha).le
  have h₁ := left.1.dist_triangle_left v
  have h₂ := h.reachable.dist_triangle_left v
  have h₃ := SimpleGraph.dist_eq_one_iff_adj.mpr h
  omega

/-- In a finite symmetric nonnegative loopless connectome, if `x ∼ y` and `0 ≤ α ≤ 1`, the
hop transport distance of the two α-lazy walk laws is at most three. Nonzero product mass
travels from `x` or a neighbor of `x` to `y` or a neighbor of `y` in at most three hops.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (1)–(3) and (9),
<https://doi.org/10.1038/s41467-019-12915-x>; this bound is derived here. -/
theorem stepDistance_le_three {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : (posWeightGraph C.weight).Adj x y) :
    C.stepDistance α x y (C.strength_pos h) (C.strength_pos h.symm) ≤ 3 := by
  let p := C.stepLaw α x (C.strength_pos h)
  let q := C.stepLaw α y (C.strength_pos h.symm)
  let π := fun u v => p.val u * q.val v
  have hπ : IsCoupling p.val q.val π := isCoupling_mul p.property q.property
  refine (earthmover_le_transportCost hπ).trans ?_
  calc transportCost (fun u v => ((posWeightGraph C.weight).dist u v : ℝ)) π
         ≤ ∑ u, ∑ v, π u v * 3 := by
         refine Finset.sum_le_sum fun u _ => Finset.sum_le_sum fun v _ => ?_
         by_cases hu : p.val u = 0
         · simp [π, hu]
         by_cases hv : q.val v = 0
         · simp [π, hv]
         exact mul_le_mul_of_nonneg_left
           (by
              change ((posWeightGraph C.weight).dist u v : ℝ) ≤ 3
              exact_mod_cast C.hops_le_three h (C.step_local α _ hu) (C.step_local α _ hv))
           (hπ.1 u v)
       _ = 3 := by simp only [← Finset.sum_mul, hπ.2.1, p.property.2, one_mul]

/-- In a finite symmetric nonnegative loopless connectome, for every edge `x ∼ y` and
`0 ≤ α ≤ 1`, its α-lazy Ollivier–Ricci curvature lies in the closed interval `[-2,1]`.
There is no nonnegativity hypothesis on curvature.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (9),
<https://doi.org/10.1038/s41467-019-12915-x>; both bounds are derived here. -/
theorem edgeCurvature_mem_Icc {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : (posWeightGraph C.weight).Adj x y) :
    C.edgeCurvature α h ∈ Set.Icc (-2 : ℝ) 1 := by
  simp only [edgeCurvature, pairCurvature, SimpleGraph.dist_eq_one_iff_adj.mpr h,
    Nat.cast_one, div_one, Set.mem_Icc]
  constructor <;> linarith [C.stepDistance_le_three α h,
    C.stepDistance_nonneg α x y (C.strength_pos h) (C.strength_pos h.symm)]

/-- In a finite symmetric nonnegative loopless connectome, for an edge and `0 ≤ α ≤ 1`,
curvature is nonnegative exactly when the α-lazy walk laws are at transport distance at most
one (the distance between the endpoints).

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (9),
<https://doi.org/10.1038/s41467-019-12915-x>; the sign criterion is derived here. -/
theorem edgeCurvature_nonneg_iff {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (α : unitInterval) {x y : V} (h : (posWeightGraph C.weight).Adj x y) :
    0 ≤ C.edgeCurvature α h ↔
      C.stepDistance α x y (C.strength_pos h) (C.strength_pos h.symm) ≤ 1 := by
  simp [edgeCurvature, pairCurvature, SimpleGraph.dist_eq_one_iff_adj.mpr h]

/-- At a region `x` in a finite symmetric nonnegative loopless connectome, scalar node
curvature is the sum of zero-idleness edge curvatures over its neighbors (zero at an isolate).

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (10),
<https://doi.org/10.1038/s41467-019-12915-x>. -/
noncomputable def nodeCurvature {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (x : V) : ℝ := by
  classical
  exact ∑ y, if h : (posWeightGraph C.weight).Adj x y then C.edgeCurvature 0 h else 0

/-- At a region `x` in a finite symmetric nonnegative loopless connectome, weighted scalar
node curvature is the sum over neighbors `y` of `wₓᵧ / (∑ z, wₓ𝓏)` times the zero-idleness
edge curvature. Non-neighbors contribute zero, and the empty sum at an isolate is zero.

Sources: Farooq et al., *Nature Communications* 10, 4937 (2019), Methods, (11),
<https://doi.org/10.1038/s41467-019-12915-x>; the empty-sum convention is explicit here. -/
noncomputable def weightedNodeCurvature {V : Type*} [Fintype V] [DecidableEq V] (C : Weights V)
    (x : V) : ℝ := by
  classical
  exact ∑ y, if h : (posWeightGraph C.weight).Adj x y then
    (C.neighborLaw x (C.strength_pos h)).val y * C.edgeCurvature 0 h else 0

end Weights
end Connectome
