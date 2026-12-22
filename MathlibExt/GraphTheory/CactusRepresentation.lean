/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Graph.WeightedCactus
public import Mathlib.Combinatorics.Graph.Connected.EdgeCut
public import Mathlib.Combinatorics.Graph.Maps
public import Mathlib.Data.Set.Finite.Lemmas
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic

/-!
# Cactus representations of global and terminal minimum cuts

A global representation records whole shores. A Steiner representation records only splits of
the terminal set: different optimal shores can realize the same split. Empty cactus nodes are
allowed, and the two shores of a split are not counted as different unordered bipartitions.

Labelled parallel edges are retained when vertices are identified. An edge mapped to a loop
crosses no quotient cut, so there is no need to delete such loops in the contraction argument.
-/

public section

namespace WeightedCactus

open Set

variable {V W E F : Type*} [Finite E] [Finite F]

/-- **Weight of a multigraph cut.** Sum the weights of the edge labels with one endpoint in the
shore and the other outside. Parallel edges count separately; loops do not contribute.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, p. 1](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=1).
Only the boundary sum is defined here, including for trivial shores. -/
@[expose] noncomputable def shoreWeight (G : Graph V E) (w : E → ℝ) (S : Set V) : ℝ :=
  ∑ e ∈ (Set.toFinite (G.edgeCut S)).toFinset, w e

/-- **Steiner cut shore.** A shore lies in the vertex set and has at least one terminal on each
side. Taking all vertices as terminals gives the nontrivial global cuts.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [§2, p. 6](https://arxiv.org/pdf/2311.10706v1#page=8). -/
@[expose] def SeparatesTerminals (G : Graph V E) (R S : Set V) : Prop :=
  S ⊆ G.vertexSet ∧ (R ∩ S).Nonempty ∧ (R \ S).Nonempty

/-- **Minimum terminal cut value.** The value $\lambda$ is the attained minimum boundary weight
among shores separating the terminals. If no such shore exists, no value is a minimum.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [§2, p. 6](https://arxiv.org/pdf/2311.10706v1#page=8). -/
@[expose] def IsTerminalCutValue (G : Graph V E) (w : E → ℝ) (R : Set V) (lam : ℝ) : Prop :=
  IsLeast (shoreWeight G w '' {S | SeparatesTerminals G R S}) lam

/-- **Minimum cut shores at a specified value.** For a terminal set $R$ and a given minimum
value $\lambda$, these are the shores that split $R$ and have boundary weight $\lambda$.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [§2, p. 6](https://arxiv.org/pdf/2311.10706v1#page=8). -/
@[expose] def cutShoresAt (G : Graph V E) (w : E → ℝ) (R : Set V) (lam : ℝ) : Set (Set V) :=
  {S | SeparatesTerminals G R S ∧ shoreWeight G w S = lam}

/-- **Complementary shores give the same minimum terminal split.** For terminals $R$ in the
vertex set and any specified weight, a subset $U$ of the terminals is the trace of a cut
shore at that weight if and only if its complement in $R$ is. In particular, testing the two
orientations separately does not change the unordered minimum partitions represented.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [§2, pp. 5–6](https://arxiv.org/pdf/2311.10706v1#page=7),
for the A-cut convention; the complement symmetry is proved here. -/
theorem terminalTrace_compl {G : Graph V E} {w : E → ℝ} {R : Set V} (hr : R ⊆ G.vertexSet)
    (lam : ℝ) (U : Set R) :
    let tr := fun S : Set V ↦ (Subtype.val : R → V) ⁻¹' S
    Uᶜ ∈ tr '' cutShoresAt G w R lam ↔ U ∈ tr '' cutShoresAt G w R lam := by
  intro tr
  have flip (X : Set R) : X ∈ tr '' cutShoresAt G w R lam → Xᶜ ∈ tr '' cutShoresAt G w R lam := by
    rintro ⟨S, ⟨⟨_, ⟨x, hx, sx⟩, y, hy, sy⟩, eq⟩, rfl⟩
    refine ⟨G.vertexSet \ S,
      ⟨⟨Set.sdiff_subset, ⟨y, hy, hr hy, sy⟩, x, hx, fun h ↦ h.2 sx⟩, ?_⟩, ?_⟩
    · have same := G.edgeCut_vertexSet_diff (S := S)
      simpa only [shoreWeight, same] using eq
    · ext v; change (v.val ∈ G.vertexSet ∧ v.val ∉ S) ↔ v.val ∉ S
      exact and_iff_right (hr v.property)
  exact ⟨fun h ↦ compl_compl U ▸ flip Uᶜ h, flip U⟩

private abbrev pull (A : Set V) (f : V → W) (X : Set W) := A ∩ f ⁻¹' X
private abbrev proper {α : Type*} (U : Set α) := U.Nonempty ∧ Uᶜ.Nonempty
private abbrev trace {α : Type*} (R : Set α) (U : Set α) := (Subtype.val : R → α) ⁻¹' U
/-- **Cactus weighted at its minimum cut value.** The graph is a cactus with minimum cut
value $\lambda>0$. Its tree edges have weight $\lambda$ and its cycle edges weight $\lambda/2$.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, p. 1](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=1). -/
@[expose] def IsMinCutWeightedCactus (H : Graph W F) (h : F → ℝ) (lam : ℝ) :=
  IsCactus H ∧ 0 < lam ∧ (∀ e, IsTreeEdge H e → h e = lam) ∧
    (∀ e, IsCycleEdge H e → h e = lam / 2) ∧ IsTerminalCutValue H h H.vertexSet lam

/-- **Cactus representation of all global minimum cuts.** A cactus with tree-edge weight
$\lambda$ and cycle-edge weight $\lambda/2$ represents the graph if both global minimum values
are $\lambda>0$ and its minimum shores pull back to precisely the minimum shores of the graph.
The vertex map need not be surjective. Inverse images are taken on the actual graph vertices.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, main result (b), pp. 1–2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for the weighting and the representation by inverse images. -/
@[expose] def IsCactusRepresentation (G : Graph V E) (w : E → ℝ) (H : Graph W F) (h : F → ℝ)
    (φ : V → W) (lam : ℝ) : Prop :=
  IsTerminalCutValue G w G.vertexSet lam ∧ IsMinCutWeightedCactus H h lam ∧
    Set.MapsTo φ G.vertexSet H.vertexSet ∧
    (fun X ↦ G.vertexSet ∩ φ ⁻¹' X) '' cutShoresAt H h H.vertexSet lam =
      cutShoresAt G w G.vertexSet lam

/-- **Steiner cactus representation.** Map the terminals $R$ into a cactus weighted at the
Steiner minimum value $\lambda>0$, with tree edges of weight $\lambda$ and cycle edges of weight
$\lambda/2$. A nontrivial split of $R$ is induced by a minimum terminal cut in the graph if and
only if it is induced by a global minimum cut in the cactus. Cactus nodes may have no terminal.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [Definition 4.1, pp. 10–11](https://arxiv.org/pdf/2311.10706v1#page=12). -/
@[expose] def IsSteinerCactus (G : Graph V E) (w : E → ℝ) (R : Set V) (H : Graph W F) (h : F → ℝ)
    (φ : R → W) (lam : ℝ) : Prop :=
  R ⊆ G.vertexSet ∧ IsTerminalCutValue G w R lam ∧ IsMinCutWeightedCactus H h lam ∧
    (∀ x, φ x ∈ H.vertexSet) ∧
    ∀ U : Set R, U.Nonempty ∧ Uᶜ.Nonempty →
      (U ∈ (fun S : Set V ↦ (Subtype.val : R → V) ⁻¹' S) '' cutShoresAt G w R lam ↔
       U ∈ (fun X ↦ φ ⁻¹' X) '' cutShoresAt H h H.vertexSet lam)

omit [Finite E] in
private theorem sep_mono {G : Graph V E} {Q R S : Set V} (sub : Q ⊆ R)
    (hs : SeparatesTerminals G Q S) : SeparatesTerminals G R S := by
  obtain ⟨hin, ⟨x, hx, hsx⟩, y, hy, hsy⟩ := hs
  exact ⟨hin, ⟨x, sub hx, hsx⟩, y, sub hy, hsy⟩

omit [Finite E] in
private theorem sep_iff_trace {G : Graph V E} (Q S : Set V) :
    SeparatesTerminals G Q S ↔ S ⊆ G.vertexSet ∧ proper (trace Q S) := by
  constructor
  · rintro ⟨hs, ⟨x, hx, hm⟩, y, hy, hn⟩; exact ⟨hs, ⟨⟨x, hx⟩, hm⟩, ⟨y, hy⟩, hn⟩
  · rintro ⟨hs, ⟨⟨x, hx⟩, hm⟩, ⟨y, hy⟩, hn⟩; exact ⟨hs, ⟨x, hx, hm⟩, y, hy, hn⟩

private theorem roots_value {G : Graph V E} {w : E → ℝ} {Q R : Set V} (sub : Q ⊆ R)
    {lam : ℝ} (h : IsTerminalCutValue G w R lam) :
    IsTerminalCutValue G w Q lam ↔ ∃ S ∈ cutShoresAt G w R lam, SeparatesTerminals G Q S := by
  constructor
  · rintro ⟨⟨S, hs, eq⟩, _⟩; exact ⟨S, ⟨sep_mono sub hs, eq⟩, hs⟩
  · rintro ⟨S, hs, sep⟩
    exact ⟨⟨S, sep, hs.2⟩, fun _ ⟨X, hX, eq⟩ ↦ eq ▸ h.2 ⟨X, sep_mono sub hX, rfl⟩⟩

/-- **When a Steiner cactus can be reused for fewer terminals.** Suppose $Q\subseteq R$ and
a cactus represents the minimum terminal cuts for $R$ at value $\lambda$. Restricting its map
to $Q$ gives a Steiner cactus at the same value if and only if a minimum shore of the cactus
separates the images of two terminals in $Q$. In that case the represented splits are exactly
the nontrivial restrictions of the old ones. Without such a shore, $\lambda$ is not the
minimum value for $Q$.

Source: Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow
via Maximal Isolating Mincuts*, [Definition 4.1, pp. 10–11](https://arxiv.org/pdf/2311.10706v1#page=12),
for the Steiner cactus definition; the restriction criterion is not stated in the source and is
proved here. -/
theorem steinerCactus_restrict_iff {G : Graph V E} {w : E → ℝ} {H : Graph W F} {h : F → ℝ}
    {Q R : Set V} (sub : Q ⊆ R) {φ : R → W} {lam : ℝ} (rep : IsSteinerCactus G w R H h φ lam) :
    let j := Set.inclusion sub
    let ψ := φ ∘ j
    (IsSteinerCactus G w Q H h ψ lam ↔
      ∃ X ∈ cutShoresAt H h H.vertexSet lam, (ψ ⁻¹' X).Nonempty ∧ (ψ ⁻¹' X)ᶜ.Nonempty) ∧
    (IsTerminalCutValue G w Q lam ↔
      ∃ X ∈ cutShoresAt H h H.vertexSet lam, (ψ ⁻¹' X).Nonempty ∧ (ψ ⁻¹' X)ᶜ.Nonempty) ∧
    ∀ U : Set Q, U.Nonempty ∧ Uᶜ.Nonempty →
      (U ∈ (fun S : Set V ↦ (Subtype.val : Q → V) ⁻¹' S) '' cutShoresAt G w Q lam ↔
       U ∈ (fun S ↦ j ⁻¹' S) ''
         ((fun S : Set V ↦ (Subtype.val : R → V) ⁻¹' S) '' cutShoresAt G w R lam)) := by
  intro j ψ
  obtain ⟨valid, vR, data, nodes, exactR⟩ := rep
  have liftProper {U : Set R} (hp : proper (j ⁻¹' U)) : proper U := by
    obtain ⟨⟨x, hx⟩, y, hy⟩ := hp; exact ⟨⟨j x, hx⟩, j y, hy⟩
  have traces (U : Set Q) (pU : proper U) :
      U ∈ trace Q '' cutShoresAt G w Q lam ↔
      U ∈ (fun Z ↦ j ⁻¹' Z) '' (trace R '' cutShoresAt G w R lam) := by
    constructor
    · rintro ⟨S, hs, rfl⟩; exact ⟨trace R S, ⟨S, ⟨sep_mono sub hs.1, hs.2⟩, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨S, hs, rfl⟩, eq⟩
      change trace Q S = U at eq
      have hp : proper (trace Q S) := eq.symm ▸ pU
      exact ⟨S, ⟨(sep_iff_trace Q S).mpr ⟨hs.1.1, hp⟩, hs.2⟩, eq⟩
  have exactQ (U : Set Q) (pU : proper U) :
      U ∈ trace Q '' cutShoresAt G w Q lam ↔
      U ∈ (fun X ↦ ψ ⁻¹' X) '' cutShoresAt H h H.vertexSet lam := by
    rw [traces U pU]; constructor
    · rintro ⟨Z, hZ, rfl⟩; obtain ⟨X, hX, eq⟩ := (exactR Z (liftProper pU)).mp hZ
      exact ⟨X, hX, congrArg (fun Y ↦ j ⁻¹' Y) eq⟩
    · rintro ⟨X, hX, rfl⟩
      have z := (exactR (φ ⁻¹' X) (liftProper (U := φ ⁻¹' X) pU)).mpr ⟨X, hX, rfl⟩
      exact ⟨φ ⁻¹' X, z, rfl⟩
  have iffval : IsTerminalCutValue G w Q lam ↔
      ∃ X ∈ cutShoresAt H h H.vertexSet lam, proper (ψ ⁻¹' X) := by
    rw [roots_value sub vR]; constructor
    · rintro ⟨S, hs, sep⟩; have pU := ((sep_iff_trace Q S).mp sep).2
      obtain ⟨X, hX, eq⟩ := (exactQ (trace Q S) pU).mp ⟨S, ⟨sep, hs.2⟩, rfl⟩
      change ψ ⁻¹' X = trace Q S at eq
      exact ⟨X, hX, eq.symm ▸ pU⟩
    · rintro ⟨X, hX, pX⟩
      obtain ⟨S, hS, _⟩ := (exactQ (ψ ⁻¹' X) pX).mpr ⟨X, hX, rfl⟩
      exact ⟨S, ⟨sep_mono sub hS.1, hS.2⟩, hS.1⟩
  exact ⟨⟨fun h ↦ iffval.mp h.2.1,
    fun h ↦ ⟨sub.trans valid, iffval.mpr h, data, fun x ↦ nodes (j x), exactQ⟩⟩,
    iffval, traces⟩

/-- **Global-to-terminal restriction of a cactus representation.** For a graph with global
cut value $\lambda$ and an exact cactus representation, retain only a subset $R$ of its
vertices as terminals. The same cactus and the restricted map represent the terminal cuts at
value $\lambda$ exactly when an original minimum cut separates two of the retained terminals.

Sources:
- E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum edge cuts
  of a graph*, [§1, main result (b), p. 2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2), for the global pullback.
- Z. He, S.-E. Huang and T. Saranurak, *Cactus Representations in Polylogarithmic Max-flow via
  Maximal Isolating Mincuts*, [Definition 4.1, pp. 10–11](https://arxiv.org/pdf/2311.10706v1#page=12),
  for the terminal representation. The reuse criterion is not stated in either source and is
  proved here. -/
theorem cactusRepresentation_terminal_iff {G : Graph V E} {w : E → ℝ} {H : Graph W F} {h : F → ℝ}
    {φ : V → W} {lam : ℝ} (rep : IsCactusRepresentation G w H h φ lam) (R : Set V)
    (sub : R ⊆ G.vertexSet) :
    IsSteinerCactus G w R H h (fun x ↦ φ x.val) lam ↔
      ∃ S ∈ cutShoresAt G w G.vertexSet lam, SeparatesTerminals G R S := by
  obtain ⟨val, data, maps, all⟩ := rep
  rw [← roots_value sub val]
  refine ⟨fun h ↦ h.2.1, fun vR ↦ ⟨sub, vR, data, fun x ↦ maps (sub x.property), ?_⟩⟩
  intro U hp
  constructor
  · rintro ⟨S, hS, rfl⟩
    have hg : S ∈ cutShoresAt G w G.vertexSet lam := ⟨sep_mono sub hS.1, hS.2⟩
    obtain ⟨X, hX, eq⟩ := all.symm ▸ hg
    refine ⟨X, hX, ?_⟩; ext x
    change φ x.val ∈ X ↔ x.val ∈ S; rw [← eq]; exact (and_iff_right (sub x.property)).symm
  · rintro ⟨X, hX, eq⟩
    let S := pull G.vertexSet φ X
    have hs : S ∈ cutShoresAt G w G.vertexSet lam := all ▸ ⟨X, hX, rfl⟩
    have tr : trace R S = U := by
      rw [← eq]; ext x; change (x.val ∈ G.vertexSet ∧ φ x.val ∈ X) ↔ _
      exact and_iff_right (sub x.property)
    have nontr : proper (trace R S) := tr.symm ▸ hp
    exact ⟨S, ⟨(sep_iff_trace R S).mpr ⟨hs.1.1, nontr⟩, hs.2⟩, tr⟩

/-- **Cut weights commute with vertex identification.** If a map $q$ identifies vertices,
the cut in the image graph with shore $X$ has precisely the boundary edge labels and weight
of its inverse image on the original vertices. This includes parallel edges and collapsed loops.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, pp. 1–2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=1),
for boundary weights and pulling cuts back along a vertex map; the weight identity for the image
multigraph is not stated there and is proved here. -/
theorem identified_cut_weight (G : Graph V E) (w : E → ℝ) (q : V → W) (X : Set W) :
    let S := G.vertexSet ∩ q ⁻¹' X
    (G.map q).edgeCut X = G.edgeCut S ∧ shoreWeight (G.map q) w X = shoreWeight G w S := by
  intro S
  have eq : (G.map q).edgeCut X = G.edgeCut S := by
    ext e; rw [Graph.mem_edgeCut_iff, Graph.mem_edgeCut_iff]; constructor
    · rintro ⟨_, _, ⟨u, v, link, rfl, rfl⟩, hu, hv⟩
      exact ⟨u, v, link, ⟨link.left_mem, hu⟩, fun h ↦ hv h.2⟩
    · rintro ⟨u, v, link, hu, hv⟩
      exact ⟨q u, q v, link.map q, hu.2, fun h ↦ hv ⟨link.right_mem, h⟩⟩
  exact ⟨eq, by simp only [shoreWeight, eq]⟩

omit [Finite E] in
private theorem mapped_sep {G : Graph V E} {R : Set V} (sub : R ⊆ G.vertexSet) (q : V → W)
    {X : Set W} (hx : X ⊆ (G.map q).vertexSet) :
    SeparatesTerminals (G.map q) (q '' R) X ↔ SeparatesTerminals G R (pull G.vertexSet q X) := by
  constructor
  · rintro ⟨_, ⟨_, ⟨x, hr, rfl⟩, hx⟩, _, ⟨y, hy, rfl⟩, hn⟩
    exact ⟨Set.inter_subset_left, ⟨x, hr, sub hr, hx⟩, y, hy, fun h ↦ hn h.2⟩
  · rintro ⟨_, ⟨x, hr, _, hit⟩, y, hy, no⟩
    exact ⟨hx, ⟨q x, ⟨x, hr, rfl⟩, hit⟩, q y, ⟨y, hy, rfl⟩, fun h ↦ no ⟨sub hy, h⟩⟩

/-- **Identifying vertices without losing a minimum cut.** Fix an attained minimum terminal
cut value $\lambda$. Identifying vertices by $q$ preserves this value and all minimum shores,
with a bijection by inverse image, if and only if no original minimum shore separates two
vertices identified by $q$. This concerns complete shores, not just their terminal traces.
Taking all vertices as terminals gives the global version.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, main result (a,b), p. 2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for globally inseparable vertices and cut pullbacks. The equivalence, for the image multigraph
and arbitrary terminals, is not stated in the source and is proved here. -/
theorem mincut_quotient_iff {G : Graph V E} {w : E → ℝ} {R : Set V} {lam : ℝ}
    (sub : R ⊆ G.vertexSet) (val : IsTerminalCutValue G w R lam) (q : V → W) :
    (∀ S ∈ cutShoresAt G w R lam, ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet,
      q x = q y → (x ∈ S ↔ y ∈ S)) ↔
    IsTerminalCutValue (G.map q) w (q '' R) lam ∧
    Set.BijOn (fun X ↦ G.vertexSet ∩ q ⁻¹' X) (cutShoresAt (G.map q) w (q '' R) lam)
      (cutShoresAt G w R lam) := by
  let Q := G.map q
  have image_id {X : Set W} (hx : X ⊆ Q.vertexSet) : q '' pull G.vertexSet q X = X := by
    ext x; refine ⟨fun ⟨u, hu, e⟩ ↦ e ▸ hu.2, fun h ↦ ?_⟩
    obtain ⟨u, hu, rfl⟩ := hx h; exact ⟨u, ⟨hu, h⟩, rfl⟩
  have cost (X : Set W) := (identified_cut_weight G w q X).2
  constructor
  · intro compatible
    have keep {S : Set V} (hS : S ∈ cutShoresAt G w R lam) : pull G.vertexSet q (q '' S) = S := by
      ext x
      constructor
      · rintro ⟨hx, y, hy, eq⟩; exact (compatible S hS y (hS.1.1 hy) x hx eq).mp hy
      · intro hx; exact ⟨hS.1.1 hx, x, hx, rfl⟩
    have push {S : Set V} (hS : S ∈ cutShoresAt G w R lam) :
        q '' S ∈ cutShoresAt Q w (q '' R) lam := by
      have hx : q '' S ⊆ Q.vertexSet := Set.image_mono hS.1.1
      have hs := keep hS
      refine ⟨(mapped_sep sub q hx).mpr (hs.symm ▸ hS.1), (cost _).trans ?_⟩
      rw [show G.vertexSet ∩ q ⁻¹' (q '' S) = S from hs]; exact hS.2
    obtain ⟨S, sep, hs⟩ := val.1
    obtain ⟨pushed, eq⟩ := push (show S ∈ cutShoresAt G w R lam from ⟨sep, hs⟩)
    refine ⟨⟨⟨q '' S, pushed, eq⟩, ?_⟩, ?_, ?_, ?_⟩
    · rintro _ ⟨X, hX, rfl⟩; rw [cost]
      exact val.2 ⟨_,(mapped_sep sub q hX.1).mp hX, rfl⟩
    · intro X hX; exact ⟨(mapped_sep sub q hX.1.1).mp hX.1,(cost X).symm.trans hX.2⟩
    · intro X hX Y hY eq
      exact (image_id hX.1.1).symm.trans ((congrArg (Set.image q) eq).trans (image_id hY.1.1))
    · intro S hS; exact ⟨q '' S, push hS, keep hS⟩
  · rintro ⟨_, bij⟩ S hS x hx y hy eq
    obtain ⟨X, _, rfl⟩ := bij.surjOn hS
    change (x ∈ G.vertexSet ∧ q x ∈ X) ↔ y ∈ G.vertexSet ∧ q y ∈ X
    simp only [hx, hy, eq, true_and]

/-- **Factoring an exact cactus representation through a quotient.** Suppose the global
minimum cut value of the original graph is $\lambda$. A cactus with the composite map
$\psi\circ q$ represents all its minimum cuts exactly if and only if $q$ identifies no pair
separated by such a cut and the same cactus with map $\psi$ represents the image graph at
value $\lambda$. Surjectivity onto all cactus nodes is not required.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, main result (a,b), p. 2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for inseparable vertices and representation by preimages. The equivalence for a specified
quotient and composite map is not stated in the source and is proved here. -/
theorem cactusRepresentation_comp_iff {Z : Type*} {G : Graph V E} {w : E → ℝ} {H : Graph Z F}
    {h : F → ℝ} {lam : ℝ} (val : IsTerminalCutValue G w G.vertexSet lam) (q : V → W) (ψ : W → Z) :
    IsCactusRepresentation G w H h (ψ ∘ q) lam ↔
      IsCactusRepresentation (G.map q) w H h ψ lam ∧
      ∀ S ∈ cutShoresAt G w G.vertexSet lam, ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet,
        q x = q y → (x ∈ S ↔ y ∈ S) := by
  let Q := G.map q
  let A := cutShoresAt G w G.vertexSet lam
  let B := cutShoresAt Q w Q.vertexSet lam
  let C := cutShoresAt H h H.vertexSet lam
  let p := pull G.vertexSet q
  let t := pull Q.vertexSet ψ
  let f := pull G.vertexSet (ψ ∘ q)
  have compose (X : Set Z) : p (t X) = f X := by
    ext x; change (x ∈ G.vertexSet ∧ q x ∈ Q.vertexSet ∧ ψ (q x) ∈ X) ↔
      x ∈ G.vertexSet ∧ ψ (q x) ∈ X
    exact ⟨fun h ↦ ⟨h.1, h.2.2⟩, fun h ↦ ⟨h.1, ⟨x, h.1, rfl⟩, h.2⟩⟩
  have inject {X Y : Set W} (hx : X ⊆ Q.vertexSet) (hy : Y ⊆ Q.vertexSet)
      (eq : p X = p Y) : X = Y := by
    ext y; by_cases hv : y ∈ Q.vertexSet
    · obtain ⟨x, hx, rfl⟩ := hv
      simpa only [p, pull, Set.mem_inter_iff, Set.mem_preimage, hx, true_and] using
        Set.ext_iff.mp eq x
    · exact iff_of_false (fun h ↦ hv (hx h)) (fun h ↦ hv (hy h))
  have quotient := mincut_quotient_iff (R := G.vertexSet) (Subset.rfl) val q
  constructor
  · rintro ⟨_, data, nodes, family⟩
    change f '' C = A at family
    have safe : ∀ S ∈ A, ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet, q x = q y → (x ∈ S ↔ y ∈ S) := by
      intro S hs x hx y hy eq; obtain ⟨X, _, rfl⟩ := family.symm ▸ hs
      change (x ∈ G.vertexSet ∧ ψ (q x) ∈ X) ↔ y ∈ G.vertexSet ∧ ψ (q y) ∈ X
      simp [hx, hy, eq]
    obtain ⟨vq, bij⟩ := quotient.mp safe
    change Set.BijOn p B A at bij
    refine ⟨⟨vq, data, fun _ ⟨x, hx, e⟩ ↦ e ▸ nodes hx, ?_⟩, safe⟩
    change t '' C = B
    apply Set.Subset.antisymm
    · rintro _ ⟨X, hX, rfl⟩
      have hmem : f X ∈ A := family ▸ ⟨X, hX, rfl⟩
      obtain ⟨Y, hY, e⟩ := bij.surjOn hmem
      have eq := inject hY.1.1 (Set.inter_subset_left (s := Q.vertexSet) (t := ψ ⁻¹' X))
        (e.trans (compose X).symm)
      change Y = t X at eq; exact eq ▸ hY
    · intro Y hY
      have hmem := bij.mapsTo hY
      obtain ⟨X, hX, e⟩ := family.symm ▸ hmem
      exact ⟨X, hX, inject Set.inter_subset_left hY.1.1 ((compose X).trans e)⟩
  · rintro ⟨⟨_, data, nodes, family⟩, safe⟩
    have bij := (quotient.mp safe).2
    change Set.BijOn p B A at bij
    change t '' C = B at family
    refine ⟨val, data, fun x hx ↦ nodes ⟨x, hx, rfl⟩, ?_⟩
    change f '' C = A; rw [← bij.image_eq]
    rw [← family, Set.image_image]
    exact congrArg (fun g ↦ g '' C) (funext (fun X ↦ (compose X).symm))

omit [Finite E] in
private theorem pair_sep {G : Graph V E} {x y : V} {S : Set V} (hs : S ⊆ G.vertexSet) :
    SeparatesTerminals G {x, y} S ↔ ¬ (x ∈ S ↔ y ∈ S) := by
  constructor
  · rintro ⟨_, ⟨u, hu, hit⟩, v, hv, miss⟩ pair
    have hu' : u = x ∨ u = y := hu
    have hv' : v = x ∨ v = y := hv
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl <;> tauto
  · intro ne; refine ⟨hs, ?_⟩
    by_cases hx : x ∈ S
    · have hy : y ∉ S := fun h ↦ ne (iff_of_true hx h)
      exact ⟨⟨x, Or.inl rfl, hx⟩, y, Or.inr rfl, hy⟩
    · have hy : y ∈ S := by by_contra h; exact ne (iff_of_false hx h)
      exact ⟨⟨y, Or.inr rfl, hy⟩, x, Or.inl rfl, hx⟩

/-- **Pairwise test for contracting minimum-cut atoms.** Let $\lambda$ be the attained global
minimum cut value of a finite undirected weighted graph. Identifying vertices by $q$ preserves
that value and gives a bijection on minimum shores exactly when each pair of distinct vertices
in a common fiber has pairwise minimum cut value strictly larger than $\lambda$. Equality is
not sufficient.

Source: E. Dinitz, A. Karzanov and M. Lomonosov, *On the structure of the system of minimum
edge cuts of a graph*, [§1, main result (a), p. 2](https://alexander-karzanov.net/ScannedOld/76_cactus_transl.pdf#page=2),
for inseparability by global minimum cuts; the strict pairwise criterion is not stated in the
source and is proved here. -/
theorem mincut_quotient_iff_pairwise [Finite V] {G : Graph V E} {w : E → ℝ} {lam : ℝ}
    (val : IsTerminalCutValue G w G.vertexSet lam) (q : V → W) :
    (IsTerminalCutValue (G.map q) w (G.map q).vertexSet lam ∧
      Set.BijOn (fun X ↦ G.vertexSet ∩ q ⁻¹' X)
        (cutShoresAt (G.map q) w (G.map q).vertexSet lam) (cutShoresAt G w G.vertexSet lam)) ↔
    ∀ x ∈ G.vertexSet, ∀ y ∈ G.vertexSet, x ≠ y → q x = q y →
      ∃ μ, IsTerminalCutValue G w {x, y} μ ∧ lam < μ := by
  refine (mincut_quotient_iff (R := G.vertexSet) Subset.rfl val q).symm.trans ?_
  constructor
  · intro safe x hx y hy ne eq
    let R : Set V := {x, y}
    let choices := {S | SeparatesTerminals G R S}
    have feasible : ({x} : Set V) ∈ choices :=
      ⟨Set.singleton_subset_iff.mpr hx, ⟨x, Or.inl rfl, rfl⟩, y, Or.inr rfl, ne.symm⟩
    obtain ⟨S, hS, low⟩ :=
      Set.exists_min_image choices (shoreWeight G w) (Set.toFinite _) ⟨_, feasible⟩
    have sub : R ⊆ G.vertexSet := Set.insert_subset hx (Set.singleton_subset_iff.mpr hy)
    have hg := sep_mono sub hS
    refine ⟨shoreWeight G w S, ⟨⟨S, hS, rfl⟩, fun _ ⟨X, hX, e⟩ ↦ e ▸ low X hX⟩, ?_⟩
    refine lt_of_le_of_ne (val.2 ⟨S, hg, rfl⟩) (fun e ↦ ?_)
    exact (pair_sep hS.1).mp hS (safe S ⟨hg, e.symm⟩ x hx y hy eq)
  · intro pair S hs x hx y hy same
    by_contra different
    have ne : x ≠ y := fun eq ↦ different (eq ▸ Iff.rfl)
    obtain ⟨μ, cut, gt⟩ := pair x hx y hy ne same
    have le := cut.2 ⟨S,(pair_sep hs.1.1).mpr different, rfl⟩
    rw [hs.2] at le; exact gt.not_ge le

end WeightedCactus
