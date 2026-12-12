/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.GameTheory.SelfishRouting

/-!
# Adding roads to an affine routing network

At fixed demand, adding roads can raise total latency at equilibrium, but not by more than a
factor of $4/3$ when all augmented latencies are affine with nonnegative coefficients. We use
the finite path-incidence model: the augmented instance retains every old path, and may offer
additional paths using old or new edges.
-/

@[expose] public section

namespace MathlibExt.GameTheory.SelfishRouting.RoutingInstance

open Finset Function

variable {E E' ι P P' : Type*}

/-- **Road augmentation.** An inclusion of routing instances $G$ into $H$ embeds both roads
and paths. Each old path keeps its commodity and exactly its old roads, and each old road
keeps its latency function. Paths outside the image are unrestricted.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, Corollary 8.1.10 and its proof, p. 153 (adding
roads to one source–destination network). The commodity-preserving path and edge embeddings are
defined here. -/
structure RoadAugmentation (G : RoutingInstance E ι P) (H : RoutingInstance E' ι P') where
  /-- **Old roads.** Inclusion of the roads of $G$ among those of $H$. -/
  edge : E ↪ E'
  /-- **Old paths.** Inclusion of the paths of $G$ among those of $H$. -/
  path : P ↪ P'
  /-- **Demand class.** An embedded path serves the same commodity in $H$ as in $G$. -/
  commodity_path (p : P) : H.commodity (path p) = G.commodity p
  /-- **Path incidence.** An old path in $H$ uses exactly the images of its roads in $G$. -/
  edges_path (p : P) : H.edges (path p) = (G.edges p).map edge
  /-- **Old latencies.** Each road from $G$ retains its latency function in $H$. -/
  latency_edge (e : E) : H.latency (edge e) = G.latency e

namespace RoadAugmentation

variable {G : RoutingInstance E ι P} {H : RoutingInstance E' ι P'} (φ : G.RoadAugmentation H)
variable [Fintype P] [Fintype P']

private lemma sum_filter_extend (f : P → ℝ) (s : P' → Prop) [DecidablePred s] :
    ∑ q with s q, extend φ.path f 0 q = ∑ p with s (φ.path p), f p := by
  simp only [sum_filter]
  symm
  apply Fintype.sum_of_injective φ.path φ.path.injective
  · intro q hq
    rw [extend_apply' _ _ _ hq]
    simp
  · intro p
    rw [φ.path.injective.extend_apply]

/-- **Zero extension preserves demand.** An old flow feasible for $r$ remains feasible for
$r$ when copied to the embedded paths and set to zero on every other path.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, proof of Corollary 8.1.10, p. 153, which compares
optimal costs using that every flow of the original network is a flow of the augmented one; this
identity is proved here. -/
theorem isFeasible_extend [DecidableEq ι] {r : ι → ℝ} {f : P → ℝ} (hf : G.IsFeasible r f) :
    H.IsFeasible r (extend φ.path f 0) := by
  refine ⟨fun q => ?_, fun i => ?_⟩
  · by_cases h : q ∈ Set.range φ.path
    · obtain ⟨p, rfl⟩ := h
      simpa only [φ.path.injective.extend_apply] using hf.1 p
    · rw [extend_apply' _ _ _ h]
      exact le_rfl
  · rw [φ.sum_filter_extend f (fun q => H.commodity q = i)]
    simpa only [φ.commodity_path] using hf.2 i

variable [DecidableEq E] [DecidableEq E']

/-- **Edge loads under zero extension.** Extending an old path flow by zero leaves the load
of each old road unchanged and gives load $0$ to every newly added road.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, proof of Corollary 8.1.10, p. 153, which compares
optimal costs using that every flow of the original network is a flow of the augmented one; this
identity is proved here. -/
theorem edgeFlow_extend (f : P → ℝ) :
    H.edgeFlow (extend φ.path f 0) = extend φ.edge (G.edgeFlow f) 0 := by
  funext e'
  rw [edgeFlow, φ.sum_filter_extend f (fun q => e' ∈ H.edges q)]
  by_cases h : e' ∈ Set.range φ.edge
  · obtain ⟨e, rfl⟩ := h
    simp [edgeFlow, φ.edges_path, φ.edge.injective.extend_apply]
  · rw [extend_apply' _ _ _ h]
    have hn (p : P) : e' ∉ H.edges (φ.path p) := by
      rw [φ.edges_path]
      rintro he
      obtain ⟨e, _, he'⟩ := mem_map.mp he
      exact h ⟨e, he'⟩
    simp [hn]

variable [Fintype E] [Fintype E']

/-- **Zero extension preserves total latency.** The total cost of any old path flow $f$ is
unchanged when it is extended by zero to the augmented network.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, proof of Corollary 8.1.10, p. 153, which compares
optimal costs using that every flow of the original network is a flow of the augmented one; this
identity is proved here. -/
theorem cost_extend (f : P → ℝ) : H.cost (extend φ.path f 0) = G.cost f := by
  simp only [cost, φ.edgeFlow_extend]
  symm
  apply Fintype.sum_of_injective φ.edge φ.edge.injective
  · intro e h
    simp [extend_apply' _ _ _ h]
  · intro e
    rw [φ.edge.injective.extend_apply, φ.latency_edge]

include φ in
/-- **Adding roads raises equilibrium latency by at most a factor of $4/3$.** Let both networks
have finitely many roads and paths, with a finite set of commodities, and suppose the augmented
network has latencies $a_e x+b_e$ with $a_e,b_e\ge 0$. For the same demand vector, the total
latency of a feasible Wardrop flow in the augmented network is at most $4/3$ times the total
latency of any feasible old flow, in particular any old equilibrium.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §8.1.2, Corollary 8.1.10, p. 153, states the factor $4/3$
for Nash latency after adding roads in the unit-demand single-commodity setting. Its proof
compares optimal costs by inclusion. The finite multicommodity bound against any feasible old
flow at common demand is proved here. -/
theorem cost_le_four_thirds_of_affine [Finite ι] [DecidableEq ι] {r : ι → ℝ}
    {f : P → ℝ} {g : P' → ℝ} {a b : E' → ℝ} (ha : ∀ e, 0 ≤ a e) (hb : ∀ e, 0 ≤ b e)
    (hlat : ∀ e x, H.latency e x = a e * x + b e) (hf : G.IsFeasible r f)
    (hg : H.IsFeasible r g) (hw : H.IsWardrop g) : H.cost g ≤ 4 / 3 * G.cost f := by
  simpa only [φ.cost_extend] using hw.cost_le_of_affine ha hb hlat hg (φ.isFeasible_extend hf)

end RoadAugmentation

end MathlibExt.GameTheory.SelfishRouting.RoutingInstance
