/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.ZigZagExpanderFamily

import Mathlib.Tactic.Ring

/-!
# Walks in rotation maps, invariant vertex sets and restriction

A rotation map `G` on `V` with labels `L` (O. Reingold, S. Vadhan and A. Wigderson, *Entropy
waves, the zig-zag graph product, and new constant-degree expanders*, Ann. of Math. 155 (2002),
Definition 2.1) describes a walk by a list of labels: start at `u` and follow the edge with each
label in turn. O. Reingold, *Undirected connectivity in log-space*, J. ACM 55 (2008), Section 3,
works with the connected components of a regular graph and transports the spectral bounds of
squaring and the zig-zag product to the restriction of the graphs to one component; this file
provides that bookkeeping.

* `RotationMap.walkEnd`, `RotationMap.Reachable`: the endpoint of a walk and reachability, an
  equivalence relation (`RotationMap.reachable_equivalence`); the reverse walk is
  `RotationMap.walkBack`.
* `RotationMap.exists_walkEnd_eq_nodup`: every walk can be shortened to one whose starting
  vertices are pairwise distinct.
* `RotationMap.IsInvariant`, `RotationMap.restrict`: vertex sets invariant under every edge and the
  rotation map they carry; the classes of `Reachable` are invariant
  (`RotationMap.isInvariant_setOf_reachable`).
* `RotationMap.mapVertices` and `RotationMap.isNDLambdaGraph_mapVertices_iff`: renaming the
  vertices keeps the `(N, D, λ)` property.
* `RotationMap.restrict_square`, `RotationMap.restrict_relabel`, `RotationMap.restrict_zigzag`:
  restriction commutes with squaring, relabelling and the zig-zag product, so the spectral bounds
  `IsNDLambdaGraph.square`, `IsNDLambdaGraph.zigzag` and `IsNDLambdaGraph.zigzag_gap` hold for the
  restrictions (`RotationMap.IsNDLambdaGraph.restrict_square` and its neighbours).
* Projections: a walk in `G.square`, `G.relabel e` or `G.zigzag H` gives a walk in `G` between
  the first components (`RotationMap.walkEnd_square`, `RotationMap.walkEnd_relabel`,
  `RotationMap.exists_walkEnd_fst_of_zigzag`).
-/

@[expose] public section

open Finset Matrix

namespace MathlibExt.Combinatorics.RotationMap

open MathlibExt.Combinatorics.SpectralExpander

variable {V W K L L' : Type*}

/-- **Extensionality for rotation maps.** Two rotation maps with the same rotation are equal. -/
@[ext]
theorem ext {G H : RotationMap V L} (h : ∀ p, G.rot p = H.rot p) : G = H := by
  cases G
  cases H
  congr
  funext p
  exact h p

/-! ### Walks -/

/-- **Endpoint of a walk.** `G.walkEnd u ls` is the vertex reached from `u` by following the
edges with the labels of `ls` from left to right: `walkEnd u [] = u` and
`walkEnd u (i :: ls) = walkEnd w ls` with `w = (Rot (u, i)).1`. -/
def walkEnd (G : RotationMap V L) : V → List L → V
  | v, [] => v
  | v, i :: ls => G.walkEnd (G.rot (v, i)).1 ls

/-- **The empty walk ends where it starts.** -/
@[simp]
theorem walkEnd_nil (G : RotationMap V L) (v : V) : G.walkEnd v [] = v := rfl

/-- **Following one more label.** A walk `i :: ls` from `v` follows the edge `i`, then `ls`. -/
@[simp]
theorem walkEnd_cons (G : RotationMap V L) (v : V) (i : L) (ls : List L) :
    G.walkEnd v (i :: ls) = G.walkEnd (G.rot (v, i)).1 ls := rfl

/-- **The endpoint of a walk as a left fold** over its labels. -/
theorem walkEnd_eq_foldl (G : RotationMap V L) (u : V) (ls : List L) :
    G.walkEnd u ls = ls.foldl (fun v l => (G.rot (v, l)).1) u := by
  induction ls generalizing u with
  | nil => rfl
  | cons i ls ih => exact ih _

/-- **Walks concatenate.** Following `ls ++ ms` from `v` is following `ls`, then `ms`. -/
theorem walkEnd_append (G : RotationMap V L) (v : V) (ls ms : List L) :
    G.walkEnd v (ls ++ ms) = G.walkEnd (G.walkEnd v ls) ms := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih => exact ih _

/-- **Labels of the reverse walk.** `G.walkBack v ls` lists the labels that lead back along the
walk `ls` from its endpoint to `v`: the labels `(Rot (u, i)).2` carried at the far end of each
edge, in reverse order. -/
def walkBack (G : RotationMap V L) : V → List L → List L
  | _, [] => []
  | v, i :: ls => G.walkBack (G.rot (v, i)).1 ls ++ [(G.rot (v, i)).2]

/-- **The reverse walk returns to the start.** -/
theorem walkEnd_walkBack (G : RotationMap V L) (v : V) (ls : List L) :
    G.walkEnd (G.walkEnd v ls) (G.walkBack v ls) = v := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih =>
    rw [walkEnd_cons, walkBack, walkEnd_append, ih]
    simp [G.rot_rot]

/-- **The reverse walk has the same length.** -/
theorem length_walkBack (G : RotationMap V L) (v : V) (ls : List L) :
    (G.walkBack v ls).length = ls.length := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih => simp [walkBack, ih]

/-- **Darts of a walk.** `G.walkDarts u ls` lists the pairs `(vertex, label)` used by the walk
`ls` from `u`: its `k`-th entry is the vertex reached after `k` steps together with the next
label. -/
def walkDarts (G : RotationMap V L) : V → List L → List (V × L)
  | _, [] => []
  | v, i :: ls => (v, i) :: G.walkDarts (G.rot (v, i)).1 ls

/-- **Number of darts of a walk.** The darts of a walk are as many as its labels. -/
theorem length_walkDarts (G : RotationMap V L) (v : V) (ls : List L) :
    (G.walkDarts v ls).length = ls.length := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih => simp [walkDarts, ih]

/-- **Darts of a concatenated walk.** They are the darts of its two parts. -/
theorem walkDarts_append (G : RotationMap V L) (v : V) (ls ms : List L) :
    G.walkDarts v (ls ++ ms) = G.walkDarts v ls ++ G.walkDarts (G.walkEnd v ls) ms := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih => simp [walkDarts, ih]

/-- **Telescoping along a walk.** For every function `x` on the vertices,
`x u - x (walkEnd u ls)` is the sum over the darts `d` of the walk of `x d.1 - x (Rot d).1`. -/
theorem sub_walkEnd_eq_sum {R : Type*} [AddCommGroup R] (G : RotationMap V L) (x : V → R)
    (u : V) (ls : List L) :
    x u - x (G.walkEnd u ls) = ((G.walkDarts u ls).map fun d => x d.1 - x (G.rot d).1).sum := by
  induction ls generalizing u with
  | nil => simp [walkDarts]
  | cons i ls ih =>
    simp only [walkDarts, List.map_cons, List.sum_cons, walkEnd_cons]
    rw [← ih]
    abel

/-- **Splitting a walk at a visited vertex.** A vertex at which a step of the walk starts splits
the walk into a prefix ending at that vertex and the rest. -/
theorem exists_append_of_mem_walkDarts (G : RotationMap V L) {w u : V} {ls : List L}
    (h : u ∈ (G.walkDarts w ls).map Prod.fst) :
    ∃ ls₁ ls₂, ls = ls₁ ++ ls₂ ∧ G.walkEnd w ls₁ = u := by
  induction ls generalizing w with
  | nil => simp [walkDarts] at h
  | cons i ls ih =>
    simp only [walkDarts, List.map_cons, List.mem_cons] at h
    rcases h with h | h
    · exact ⟨[], i :: ls, rfl, h.symm⟩
    · obtain ⟨ls₁, ls₂, rfl, h1⟩ := ih h
      exact ⟨i :: ls₁, ls₂, rfl, h1⟩

/-- **Shortening a walk.** Every walk from `u` can be replaced by a walk from `u` to the same
endpoint, no longer, whose starting vertices (the first components of its darts) are pairwise
distinct. -/
theorem exists_walkEnd_eq_nodup (G : RotationMap V L) (u : V) (ls : List L) :
    ∃ ms : List L, G.walkEnd u ms = G.walkEnd u ls ∧ ms.length ≤ ls.length ∧
      ((G.walkDarts u ms).map Prod.fst).Nodup := by
  induction ls generalizing u with
  | nil => exact ⟨[], rfl, le_rfl, by simp [walkDarts]⟩
  | cons i ls ih =>
    obtain ⟨ms, hend, hlen, hnd⟩ := ih (G.rot (u, i)).1
    by_cases hu : u ∈ (G.walkDarts (G.rot (u, i)).1 ms).map Prod.fst
    · obtain ⟨ms₁, ms₂, rfl, h1⟩ := G.exists_append_of_mem_walkDarts hu
      refine ⟨ms₂, ?_, ?_, ?_⟩
      · rw [walkEnd_cons, ← hend, walkEnd_append, h1]
      · simp only [List.length_append] at hlen
        simp only [List.length_cons]
        omega
      · rw [walkDarts_append, List.map_append, h1] at hnd
        exact (List.nodup_append.1 hnd).2.1
    · refine ⟨i :: ms, by simpa using hend, by simpa using hlen, ?_⟩
      simp only [walkDarts, List.map_cons]
      exact List.nodup_cons.2 ⟨hu, hnd⟩

/-! ### Reachability -/

/-- **Reachability in a rotation map.** `v` is reachable from `u` when some walk from `u` ends at
`v`. -/
def Reachable (G : RotationMap V L) (u v : V) : Prop :=
  ∃ ls : List L, G.walkEnd u ls = v

/-- **Reachability is reflexive**, by the empty walk. -/
theorem Reachable.refl (G : RotationMap V L) (u : V) : G.Reachable u u := ⟨[], rfl⟩

/-- **Reachability is symmetric**, by the reverse walk `walkBack`. -/
theorem Reachable.symm {G : RotationMap V L} {u v : V} (h : G.Reachable u v) :
    G.Reachable v u := by
  obtain ⟨ls, rfl⟩ := h
  exact ⟨G.walkBack u ls, G.walkEnd_walkBack u ls⟩

/-- **Reachability is transitive**, by concatenating walks. -/
theorem Reachable.trans {G : RotationMap V L} {u v w : V} (h₁ : G.Reachable u v)
    (h₂ : G.Reachable v w) : G.Reachable u w := by
  obtain ⟨ls, h1⟩ := h₁
  obtain ⟨ms, h2⟩ := h₂
  exact ⟨ls ++ ms, by rw [walkEnd_append, h1, h2]⟩

/-- **Reachability is an equivalence relation.** -/
theorem reachable_equivalence (G : RotationMap V L) : Equivalence G.Reachable :=
  ⟨Reachable.refl G, Reachable.symm, Reachable.trans⟩

/-- **Neighbours are reachable.** The endpoint of every edge at `v` is reachable from `v`. -/
theorem reachable_rot (G : RotationMap V L) (v : V) (i : L) : G.Reachable v (G.rot (v, i)).1 :=
  ⟨[i], rfl⟩

/-! ### Invariant sets and restriction -/

/-- **Invariant vertex set.** `S` is invariant under `G` when every edge at a vertex of `S` ends in
`S`. -/
def IsInvariant (G : RotationMap V L) (S : Set V) : Prop :=
  ∀ v ∈ S, ∀ i, (G.rot (v, i)).1 ∈ S

/-- **Walks stay in an invariant set.** -/
theorem IsInvariant.walkEnd_mem {G : RotationMap V L} {S : Set V} (hS : G.IsInvariant S) {v : V}
    (hv : v ∈ S) (ls : List L) : G.walkEnd v ls ∈ S := by
  induction ls generalizing v with
  | nil => exact hv
  | cons i ls ih => exact ih (hS v hv i)

/-- **Reachability classes are invariant.** -/
theorem isInvariant_setOf_reachable (G : RotationMap V L) (u : V) :
    G.IsInvariant {v | G.Reachable u v} :=
  fun v hv i => Reachable.trans hv (G.reachable_rot v i)

/-- **Restriction to an invariant set.** On an invariant set `S` the rotation map of `G`
restricts to a rotation map on `S` with the same labels: `Rot (v, i) = (w, j)` with
`(w, j) = Rot_G (v, i)`. -/
def restrict (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) : RotationMap S L where
  rot p := (⟨(G.rot (p.1.1, p.2)).1, hS _ p.1.2 _⟩, (G.rot (p.1.1, p.2)).2)
  rot_rot p := by
    obtain ⟨⟨v, hv⟩, i⟩ := p
    refine Prod.ext (Subtype.ext ?_) ?_ <;> simp [G.rot_rot]

/-- **Vertices of the restricted rotation.** The restriction moves vertices as `G` does. -/
@[simp]
theorem coe_restrict_rot_fst (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (p : S × L) :
    (((G.restrict S hS).rot p).1 : V) = (G.rot (p.1, p.2)).1 := rfl

/-- **Labels of the restricted rotation.** The restriction keeps the labels of `G`. -/
@[simp]
theorem restrict_rot_snd (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (p : S × L) :
    ((G.restrict S hS).rot p).2 = (G.rot (p.1, p.2)).2 := rfl

/-- **Loops of the restriction.** A loop of `G` at a vertex of `S` is a loop of the restriction,
and conversely. -/
theorem restrict_rot_eq_self_iff (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (v : S)
    (i : L) : (G.restrict S hS).rot (v, i) = (v, i) ↔ G.rot ((v : V), i) = ((v : V), i) := by
  rw [Prod.ext_iff, Prod.ext_iff, Subtype.ext_iff]
  exact Iff.rfl

/-- **Walks in the restriction are walks in `G`.** -/
theorem coe_walkEnd_restrict (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (v : S)
    (ls : List L) : ((G.restrict S hS).walkEnd v ls : V) = G.walkEnd v ls := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih => exact ih _

/-- **Reachability in the restriction is reachability in `G`.** -/
theorem reachable_restrict_iff (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (u v : S) :
    (G.restrict S hS).Reachable u v ↔ G.Reachable u v := by
  constructor
  · rintro ⟨ls, h⟩
    exact ⟨ls, by rw [← coe_walkEnd_restrict G S hS, h]⟩
  · rintro ⟨ls, h⟩
    exact ⟨ls, Subtype.ext (by rw [coe_walkEnd_restrict, h])⟩

/-- **The restriction to a reachability class is connected.** -/
theorem reachable_restrict_setOf_reachable (G : RotationMap V L) (u : V)
    (a b : {v | G.Reachable u v}) :
    (G.restrict _ (G.isInvariant_setOf_reachable u)).Reachable a b :=
  (reachable_restrict_iff _ _ _ a b).2 (Reachable.trans (Reachable.symm a.2) b.2)

/-! ### Renaming vertices -/

/-- **Renaming the vertices of a rotation map.** For a bijection `e : V ≃ W`, the rotation map
`(w, i) ↦ (e u, j)` with `(u, j) = Rot (e⁻¹ w, i)` describes the same multigraph on `W`. -/
def mapVertices (G : RotationMap V L) (e : V ≃ W) : RotationMap W L where
  rot p := (e (G.rot (e.symm p.1, p.2)).1, (G.rot (e.symm p.1, p.2)).2)
  rot_rot p := by
    obtain ⟨w, i⟩ := p
    simp [G.rot_rot]

/-- **Walks after renaming vertices.** Walks in the renamed rotation map are the renamed walks. -/
theorem walkEnd_mapVertices (G : RotationMap V L) (e : V ≃ W) (w : W) (ls : List L) :
    (G.mapVertices e).walkEnd w ls = e (G.walkEnd (e.symm w) ls) := by
  induction ls generalizing w with
  | nil => simp
  | cons i ls ih =>
    rw [walkEnd_cons, ih]
    simp [mapVertices]

/-- **Adjacency operator after renaming vertices.** It is the renamed adjacency operator. -/
theorem adjMatrix_mapVertices_mulVec [Fintype V] [Fintype W] [Fintype L] [DecidableEq V]
    [DecidableEq W] (G : RotationMap V L) (e : V ≃ W) (x : W → ℝ) (w : W) :
    ((G.mapVertices e).adjMatrix *ᵥ x) w = (G.adjMatrix *ᵥ (x ∘ e)) (e.symm w) := by
  rw [adjMatrix_mulVec_apply, adjMatrix_mulVec_apply]
  rfl

/-- **Renaming vertices keeps the `(N, D, λ)` property**, in both directions. -/
theorem isNDLambdaGraph_mapVertices_iff [Fintype V] [Fintype W] [Fintype L] [DecidableEq V]
    [DecidableEq W] (G : RotationMap V L) (e : V ≃ W) (lam : ℝ) :
    (G.mapVertices e).IsNDLambdaGraph lam ↔ G.IsNDLambdaGraph lam := by
  have key : ∀ x : W → ℝ,
      ((G.mapVertices e).adjMatrix *ᵥ x) ⬝ᵥ ((G.mapVertices e).adjMatrix *ᵥ x) =
        (G.adjMatrix *ᵥ (x ∘ e)) ⬝ᵥ (G.adjMatrix *ᵥ (x ∘ e)) := by
    intro x
    simp only [dotProduct, adjMatrix_mapVertices_mulVec]
    exact Equiv.sum_comp e.symm
      (fun v => (G.adjMatrix *ᵥ (x ∘ e)) v * (G.adjMatrix *ᵥ (x ∘ e)) v)
  have hdot : ∀ x : W → ℝ, x ⬝ᵥ x = (x ∘ e) ⬝ᵥ (x ∘ e) := fun x => by
    simp only [dotProduct, Function.comp]
    exact (Equiv.sum_comp e (fun w => x w * x w)).symm
  have hsum : ∀ x : W → ℝ, ∑ w, x w = ∑ v, (x ∘ e) v := fun x => (Equiv.sum_comp e x).symm
  constructor
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun y hy => ?_⟩
    have hx : y = (y ∘ e.symm) ∘ e := by funext v; simp
    have hs : ∑ w, (y ∘ e.symm) w = 0 := by rw [hsum, ← hx]; exact hy
    have := h (y ∘ e.symm) hs
    rw [key, hdot, ← hx] at this
    exact this
  · rintro ⟨h0, h⟩
    refine ⟨h0, fun x hx => ?_⟩
    rw [key, hdot]
    exact h _ (by rw [← hsum]; exact hx)

/-- **Renaming vertices keeps the `(N, D, λ)` property.** -/
theorem IsNDLambdaGraph.mapVertices [Fintype V] [Fintype W] [Fintype L] [DecidableEq V]
    [DecidableEq W] {G : RotationMap V L} {lam : ℝ} (h : G.IsNDLambdaGraph lam) (e : V ≃ W) :
    (G.mapVertices e).IsNDLambdaGraph lam :=
  (isNDLambdaGraph_mapVertices_iff G e lam).2 h

/-! ### Restriction commutes with squaring, relabelling and the zig-zag product -/

/-- **Invariance under the square.** A set invariant under `G` is invariant under `G²`. -/
theorem IsInvariant.square {G : RotationMap V L} {S : Set V} (hS : G.IsInvariant S) :
    G.square.IsInvariant S :=
  fun v hv p => hS _ (hS v hv p.1) p.2

/-- **Invariance under relabelling.** A set invariant under `G` is invariant under every
relabelling of `G`. -/
theorem IsInvariant.relabel {G : RotationMap V L} {S : Set V} (hS : G.IsInvariant S) (e : L ≃ L') :
    (G.relabel e).IsInvariant S :=
  fun v hv _ => hS v hv _

/-- **Invariance under the zig-zag product.** If `S` is invariant under `G`, then the clouds over
`S`, `{p | p.1 ∈ S}`, are invariant under `G ⓩ H`. -/
theorem IsInvariant.zigzag {G : RotationMap V K} {S : Set V} (hS : G.IsInvariant S)
    (H : RotationMap K L) : (G.zigzag H).IsInvariant {p | p.1 ∈ S} :=
  fun _ hp _ => hS _ hp _

/-- **Restriction commutes with squaring.** -/
theorem restrict_square (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) :
    G.square.restrict S hS.square = (G.restrict S hS).square := by
  ext ⟨v, i, j⟩ <;> rfl

/-- **Restriction commutes with relabelling.** -/
theorem restrict_relabel (G : RotationMap V L) (S : Set V) (hS : G.IsInvariant S) (e : L ≃ L') :
    (G.relabel e).restrict S (hS.relabel e) = (G.restrict S hS).relabel e := by
  ext ⟨v, i⟩ <;> rfl

/-- **Clouds over a set.** The canonical bijection between `{p : V × K | p.1 ∈ S}` and `S × K`. -/
def cloudEquiv (S : Set V) (K : Type*) : ({p : V × K | p.1 ∈ S} : Set (V × K)) ≃ S × K where
  toFun p := (⟨p.1.1, p.2⟩, p.1.2)
  invFun q := ⟨(q.1.1, q.2), q.1.2⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- **Restriction commutes with the zig-zag product.** Restricting `G ⓩ H` to the clouds over an
invariant set `S` gives `(G restricted to S) ⓩ H`, with the vertices renamed along
`S × K ≃ {p : V × K | p.1 ∈ S}`. -/
theorem restrict_zigzag (G : RotationMap V K) (H : RotationMap K L) (S : Set V)
    (hS : G.IsInvariant S) :
    (G.zigzag H).restrict {p | p.1 ∈ S} (hS.zigzag H) =
      ((G.restrict S hS).zigzag H).mapVertices (cloudEquiv S K).symm := by
  ext ⟨q, i, j⟩ <;> rfl

/-- **Squaring the restriction.** If `G` restricted to the invariant set `S` is an
`(N, D, λ)`-graph, then `G²` restricted to `S` is an `(N, D², λ²)`-graph. -/
theorem IsNDLambdaGraph.restrict_square [Fintype L] [DecidableEq V]
    {G : RotationMap V L} {S : Set V} {hS : G.IsInvariant S} {lam : ℝ}
    [Fintype S] (h : (G.restrict S hS).IsNDLambdaGraph lam) :
    (G.square.restrict S hS.square).IsNDLambdaGraph (lam ^ 2) := by
  rw [_root_.MathlibExt.Combinatorics.RotationMap.restrict_square]
  exact h.square

/-- **Relabelling the restriction.** Relabelling keeps the `(N, D, λ)` property of the
restriction to an invariant set. -/
theorem IsNDLambdaGraph.restrict_relabel [Fintype L] [Fintype L'] [DecidableEq V]
    {G : RotationMap V L} {S : Set V} {hS : G.IsInvariant S} {lam : ℝ} [Fintype S]
    (h : (G.restrict S hS).IsNDLambdaGraph lam) (e : L ≃ L') :
    ((G.relabel e).restrict S (hS.relabel e)).IsNDLambdaGraph lam := by
  rw [_root_.MathlibExt.Combinatorics.RotationMap.restrict_relabel]
  exact h.relabel e

/-- **Zig-zag product of the restriction.** If `G` restricted to the invariant set `S` is an
`(N₁, D₁, λ₁)`-graph and `H` a `(D₁, D₂, λ₂)`-graph, then `G ⓩ H` restricted to the clouds over
`S` is an `(N₁ D₁, D₂², λ₁ + λ₂ + λ₂²)`-graph (`IsNDLambdaGraph.zigzag`). -/
theorem IsNDLambdaGraph.restrict_zigzag [Fintype K] [Fintype L] [DecidableEq V] [DecidableEq K]
    {G : RotationMap V K} {H : RotationMap K L} {S : Set V} {hS : G.IsInvariant S}
    {lam₁ lam₂ : ℝ} [Fintype S] [Fintype ({p : V × K | p.1 ∈ S} : Set (V × K))]
    (hG : (G.restrict S hS).IsNDLambdaGraph lam₁) (hH : H.IsNDLambdaGraph lam₂) :
    ((G.zigzag H).restrict {p | p.1 ∈ S} (hS.zigzag H)).IsNDLambdaGraph
      (lam₁ + lam₂ + lam₂ ^ 2) := by
  rw [_root_.MathlibExt.Combinatorics.RotationMap.restrict_zigzag]
  exact (hG.zigzag hH).mapVertices _

/-- **Zig-zag product of the restriction, spectral-gap form.** If `G` restricted to the invariant
set `S` is an `(N₁, D₁, λ₁)`-graph and `H` a `(D₁, D₂, λ₂)`-graph with `λ₂ ≤ 1`, then `G ⓩ H`
restricted to the clouds over `S` is an `(N₁ D₁, D₂², 1 - (1 - λ₁)(1 - λ₂)²)`-graph
(`IsNDLambdaGraph.zigzag_gap`). -/
theorem IsNDLambdaGraph.restrict_zigzag_gap [Fintype K] [Fintype L] [DecidableEq V]
    [DecidableEq K] {G : RotationMap V K} {H : RotationMap K L} {S : Set V} {hS : G.IsInvariant S}
    {lam₁ lam₂ : ℝ} [Fintype S] [Fintype ({p : V × K | p.1 ∈ S} : Set (V × K))]
    (hG : (G.restrict S hS).IsNDLambdaGraph lam₁) (hH : H.IsNDLambdaGraph lam₂)
    (h₂ : lam₂ ≤ 1) :
    ((G.zigzag H).restrict {p | p.1 ∈ S} (hS.zigzag H)).IsNDLambdaGraph
      (1 - (1 - lam₁) * (1 - lam₂) ^ 2) := by
  rw [_root_.MathlibExt.Combinatorics.RotationMap.restrict_zigzag]
  exact (hG.zigzag_gap hH h₂).mapVertices _

/-! ### Projecting walks -/

/-- **A walk in the square is a walk of twice the length.** Following the pairs `(i, j)` of `ls`
in `G²` is following `i, j, i', j', …` in `G`. -/
theorem walkEnd_square (G : RotationMap V L) (v : V) (ls : List (L × L)) :
    G.square.walkEnd v ls = G.walkEnd v (ls.flatMap fun p => [p.1, p.2]) := by
  induction ls generalizing v with
  | nil => rfl
  | cons p ls ih =>
    rw [walkEnd_cons, ih, List.flatMap_cons, walkEnd_append]
    rfl

/-- The flattened label list of a walk in the square has twice its length. -/
private theorem length_flatMap_pair (ls : List (L × L)) :
    (ls.flatMap fun p => [p.1, p.2]).length = 2 * ls.length := by
  induction ls with
  | nil => rfl
  | cons p ls ih =>
    simp only [List.flatMap_cons, List.length_append, List.length_cons, List.length_nil, ih]
    ring

/-- **Projecting a walk of the square.** A walk of length `m` in `G²` from `u` to `v` gives a walk
of length `2 m` in `G` from `u` to `v`. -/
theorem exists_walkEnd_of_square (G : RotationMap V L) {u v : V} {ls : List (L × L)}
    (h : G.square.walkEnd u ls = v) :
    ∃ ms : List L, ms.length = 2 * ls.length ∧ G.walkEnd u ms = v :=
  ⟨_, length_flatMap_pair ls, by rw [← walkEnd_square, h]⟩

/-- **Reachability in the square.** Reachability in `G²` implies reachability in `G`. -/
theorem Reachable.of_square {G : RotationMap V L} {u v : V} (h : G.square.Reachable u v) :
    G.Reachable u v := by
  obtain ⟨ls, h⟩ := h
  obtain ⟨ms, -, hms⟩ := G.exists_walkEnd_of_square h
  exact ⟨ms, hms⟩

/-- **A walk in a relabelling is a walk in `G`** with the labels renamed back. -/
theorem walkEnd_relabel (G : RotationMap V L) (e : L ≃ L') (v : V) (ls : List L') :
    (G.relabel e).walkEnd v ls = G.walkEnd v (ls.map e.symm) := by
  induction ls generalizing v with
  | nil => rfl
  | cons i ls ih =>
    rw [walkEnd_cons, ih]
    rfl

/-- **Reachability in a relabelling.** It implies reachability in `G`. -/
theorem Reachable.of_relabel {G : RotationMap V L} {e : L ≃ L'} {u v : V}
    (h : (G.relabel e).Reachable u v) : G.Reachable u v := by
  obtain ⟨ls, h⟩ := h
  exact ⟨ls.map e.symm, by rw [← walkEnd_relabel, h]⟩

/-- **Projecting a walk of the zig-zag product.** A walk of length `m` in `G ⓩ H` from `p` to `q`
gives a walk of length `m` in `G` from `p.1` to `q.1`: each zig-zag step moves in `G` only in its
middle step. -/
theorem exists_walkEnd_fst_of_zigzag (G : RotationMap V K) (H : RotationMap K L) (p : V × K)
    (ls : List (L × L)) :
    ∃ ms : List K, ms.length = ls.length ∧ G.walkEnd p.1 ms = ((G.zigzag H).walkEnd p ls).1 := by
  induction ls generalizing p with
  | nil => exact ⟨[], rfl, rfl⟩
  | cons ij ls ih =>
    obtain ⟨ms, hlen, h⟩ := ih ((G.zigzag H).rot (p, ij)).1
    exact ⟨(H.rot (p.2, ij.1)).1 :: ms, by simp [hlen], h⟩

/-- **Reachability in the zig-zag product.** Reachability in `G ⓩ H` implies reachability in `G`
between the first components. -/
theorem Reachable.fst_of_zigzag {G : RotationMap V K} {H : RotationMap K L} {p q : V × K}
    (h : (G.zigzag H).Reachable p q) : G.Reachable p.1 q.1 := by
  obtain ⟨ls, rfl⟩ := h
  obtain ⟨ms, -, hms⟩ := G.exists_walkEnd_fst_of_zigzag H p ls
  exact ⟨ms, hms⟩

/-- **Reachability after renaming vertices.** It is reachability before renaming. -/
theorem reachable_mapVertices_iff (G : RotationMap V L) (e : V ≃ W) (u v : W) :
    (G.mapVertices e).Reachable u v ↔ G.Reachable (e.symm u) (e.symm v) := by
  simp only [Reachable, walkEnd_mapVertices]
  constructor
  · rintro ⟨ls, h⟩
    exact ⟨ls, by rw [← h, Equiv.symm_apply_apply]⟩
  · rintro ⟨ls, h⟩
    exact ⟨ls, by rw [h, Equiv.apply_symm_apply]⟩

end MathlibExt.Combinatorics.RotationMap
