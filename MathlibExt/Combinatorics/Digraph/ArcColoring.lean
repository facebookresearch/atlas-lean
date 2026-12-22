/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Combinatorics.Digraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Combinatorics.SimpleGraph.Dart
public import Mathlib.Data.Nat.Log
import Mathlib.Combinatorics.SetFamily.LYM
import MathlibExt.Combinatorics.Order.Dilworth

/-!
# Coloring the arc graph

Two consecutive arcs must have different colors, even if one immediately reverses the other.
The information at a vertex is its set of incoming colors. In a symmetric graph, adjacent
vertices consequently receive incomparable sets. Dilworth's chain covers and Sperner's width
of the Boolean lattice give the exact threshold.
-/
namespace Digraph.ArcColoring
open Finset Function
open MathlibExt.Combinatorics.Order.DilworthWanted
variable {V E : Type*}

/-- **Arc vertices.** The directed arcs of a digraph, retaining the order of the endpoints.
A pair of opposite arcs with distinct endpoints supplies two arc vertices; a loop supplies one.

Source: Rorabaugh, Tardif, Wehlau and Zaguia, [*Iterated arc graphs*, §1, p. 1](https://arxiv.org/pdf/1610.01259#page=1). -/
public abbrev Arc (D : Digraph V) := {z : V × V // D.Adj z.1 z.2}

/-- **Directed arc graph.** Its vertices are the original arcs. One arc follows another if
its tail is the other's head; neither an immediate reversal nor a loop is discarded.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, p. 1](https://arxiv.org/pdf/1610.01259#page=1). -/
@[expose] public def delta (D : Digraph V) : Digraph (Arc D) := ⟨fun e f => e.val.2 = f.val.1⟩

/-- **Proper coloring of a digraph.** The endpoints of every arc must have different colors.
A loop makes this impossible. On a loopless digraph this is ordinary vertex coloring after
forgetting the directions.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=2). -/
@[expose] public def Colorable (D : Digraph V) (k : ℕ) :=
  ∃ c : V → Fin k, ∀ ⦃x y⦄, D.Adj x y → c x ≠ c y

/-- **Palette separation for indexed arcs.** Given separate source and target maps, a proper
coloring of consecutive arc labels exists exactly when every label gains a palette color
from its source to its target. Distinct parallel labels are retained; loops prevent a coloring.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259v1#page=5),
for the incoming-color construction; the indexed formulation keeps parallel arc identities. -/
public theorem indexed_palette_iff (src tgt : E → V) (k : ℕ) :
    (∃ c : E → Fin k, ∀ e f, tgt e = src f → c e ≠ c f) ↔
      ∃ P : V → Finset (Fin k), ∀ e, ¬P (tgt e) ⊆ P (src e) := by
  classical
  constructor
  · rintro ⟨c, valid⟩
    let P (v : V) := univ.filter fun i => ∃ e, tgt e = v ∧ c e = i
    refine ⟨P, fun e sub => ?_⟩
    have mem : c e ∈ P (tgt e) := mem_filter.mpr ⟨mem_univ _, e, rfl, rfl⟩
    obtain ⟨f, edge, eq⟩ := (mem_filter.mp (sub mem)).2
    exact valid f e edge eq
  · rintro ⟨P, sep⟩
    have ex (e : E) : ∃ i ∈ P (tgt e), i ∉ P (src e) := Finset.not_subset.mp (sep e)
    choose c ht hs using ex
    exact ⟨c, fun e f edge eq => hs f (eq ▸ edge ▸ ht e)⟩

/-- **Palette separation criterion for arc coloring.** A `k`-coloring of the arc graph is
equivalent to assigning subsets of `Fin k` to the original vertices so that each arc gains
some color from its tail to its head. At a source the incoming set may be empty.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259#page=5), specialized to proper colorings. -/
public theorem palette_iff (D : Digraph V) (k : ℕ) : Colorable (delta D) k ↔
    ∃ P : V → Finset (Fin k), ∀ ⦃x y⦄, D.Adj x y → ¬P y ⊆ P x := by
  change (∃ c : Arc D → Fin k, ∀ ⦃e f⦄, e.val.2 = f.val.1 → c e ≠ c f) ↔ _
  have bridge := indexed_palette_iff (fun e : Arc D => e.val.1) (fun e => e.val.2) k
  constructor
  · rintro ⟨c, valid⟩; obtain ⟨P, sep⟩ := bridge.mp ⟨c, fun e f link => @valid e f link⟩
    exact ⟨P, fun {x y} adj => sep ⟨(x, y), adj⟩⟩
  · rintro ⟨P, sep⟩; obtain ⟨c, valid⟩ := bridge.mpr ⟨P, fun e => sep e.prop⟩
    exact ⟨c, fun {_ _} => valid _ _⟩

/-- **Directed-cut cover criterion.** A `k`-coloring of consecutive arcs exists exactly when
`k` directed cuts cover all arcs. An arc covered by cut `i` enters its vertex set from outside.
Cuts may overlap; a coloring chooses one witnessing cut per arc.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259#page=4); the cut formulation is the coordinate form of palette separation. -/
public theorem cut_cover_iff (D : Digraph V) (k : ℕ) : Colorable (delta D) k ↔
    ∃ X : Fin k → Set V, ∀ ⦃x y⦄, D.Adj x y → ∃ i, x ∉ X i ∧ y ∈ X i := by
  classical
  rw [palette_iff]; constructor
  · rintro ⟨P, sep⟩; refine ⟨fun i => {v | i ∈ P v}, fun {x y} e => ?_⟩
    obtain ⟨i, yes, no⟩ := Finset.not_subset.mp (sep e); exact ⟨i, no, yes⟩
  · rintro ⟨X, sep⟩; refine ⟨fun v => univ.filter fun i => v ∈ X i, fun {x y} e sub => ?_⟩
    obtain ⟨i, no, yes⟩ := sep e
    exact no (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ _, yes⟩))).2

/-- **Middle-layer palette capacity.** This binomial coefficient is the maximum size of an
antichain of subsets of a `k`-element color set. Its value at zero is one: the unique
zero-color palette is empty.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorems 1–2, pp. 2–3](https://arxiv.org/pdf/1610.01259#page=2). -/
@[expose] public def capacity (k : ℕ) := k.choose (k / 2)

private abbrev Layer (k : ℕ) := {s : Finset (Fin k) // s.card = k / 2}

private lemma layer_card (k : ℕ) : Fintype.card (Layer k) = capacity k := by
  simp [Layer, capacity]

private lemma layer_sep {k : ℕ} {s t : Layer k} (ne : s ≠ t) : ¬s.val ⊆ t.val :=
  fun sub => ne (Subtype.ext (eq_of_subset_of_card_le sub (t.prop.trans s.prop.symm).le))

private lemma pack {k : ℕ} {W : Type*} (G : SimpleGraph W)
    (P : W → Finset (Fin k)) (sep : ∀ ⦃x y⦄, G.Adj x y → ¬P y ⊆ P x) :
    G.Colorable (capacity k) := by
  classical
  let B := Finset (Fin k)
  obtain ⟨A, anti, sizeA⟩ := exists_isAntichain_card_eq_maxAntichainSize (α := B)
  obtain ⟨C, cover, sizeC⟩ := exists_isChainCoverFin_card_eq_minChainCoverSize (α := B)
  have upper : C.card ≤ capacity k := by
    rw [sizeC, ← dilworth_decomposition, ← sizeA]; simpa [capacity] using anti.sperner
  choose chain inC inChain using cover.2
  let color (v : W) : C := ⟨chain (P v), inC (P v)⟩
  have valid {v w : W} (edge : G.Adj v w) : color v ≠ color w := by
    intro eq; have same : chain (P v) = chain (P w) := congrArg Subtype.val eq
    have vw : P w ∈ chain (P v) := same ▸ inChain (P w)
    have comp := (cover.1 _ (inC (P v))).total (inChain (P v)) vw
    exact comp.elim (sep edge.symm) (sep edge)
  exact (SimpleGraph.Coloring.mk color valid).colorable.mono (by simpa using upper)

/-- **General arc-coloring bounds of Entringer and Harner.** If a digraph's arcs admit `k`
colors then its vertices admit `2^k` colors. Conversely, if its vertices admit as many colors
as the middle Boolean layer, its arcs admit `k` colors. No symmetry is needed in these bounds.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 1, p. 2](https://arxiv.org/pdf/1610.01259#page=2), crediting Entringer and Harner. -/
public theorem directed_bounds (D : Digraph V) (k : ℕ) :
    (Colorable (delta D) k → Colorable D (2 ^ k)) ∧
    (Colorable D (capacity k) → Colorable (delta D) k) := by
  classical
  constructor
  · intro ok; obtain ⟨P, sep⟩ := (palette_iff D k).mp ok
    let e := Fintype.equivFinOfCardEq (α := Finset (Fin k)) (by simp : _ = 2 ^ k)
    exact ⟨e ∘ P, fun {x y} h eq => sep h ((e.injective eq).ge)⟩
  · rintro ⟨c, valid⟩; apply (palette_iff ..).mpr
    let e := (Fintype.equivFinOfCardEq (layer_card k)).symm
    exact ⟨fun v => (e (c v)).val, fun {x y} h =>
      layer_sep (fun eq => valid h (e.injective eq).symm)⟩

/-- **Arc graph of an undirected graph.** Its vertices are Mathlib darts. Two distinct darts
are adjacent when they are consecutive in either order, using Mathlib's `DartAdj`. In
particular every dart and its reverse are adjacent, unlike nonbacktracking arc graphs.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=2), for the symmetric-digraph convention. -/
@[expose] public def onDarts (G : SimpleGraph V) : SimpleGraph G.Dart :=
  SimpleGraph.fromRel G.DartAdj

private lemma simple_iff {W : Type*} (R : W → W → Prop) (irr : ∀ w, ¬R w w) (k : ℕ) :
    (SimpleGraph.fromRel R).Colorable k ↔ Colorable (Digraph.mk R) k := by
  constructor
  · rintro ⟨c⟩; exact ⟨c, fun {x y} h => c.valid ⟨fun eq => irr y (eq ▸ h), Or.inl h⟩⟩
  · rintro ⟨c, ok⟩; refine ⟨SimpleGraph.Coloring.mk c (fun {x y} h => ?_)⟩
    exact h.2.elim (fun e => ok e) (fun e => (ok e).symm)

/-- **Poljak–Rödl arc-graph coloring criterion.** The arc graph of a bidirected simple graph
is `k`-colorable if and only if the original graph is colorable by the middle-layer binomial
coefficient. This is an equivalence for every palette size, including zero.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 2, p. 2](https://arxiv.org/pdf/1610.01259#page=2), restating the theorem of Poljak and Rödl. -/
public theorem symmetric_iff (G : SimpleGraph V) (k : ℕ) :
    (onDarts G).Colorable k ↔ G.Colorable (capacity k) := by
  rw [onDarts, simple_iff _ (fun d => d.snd_ne_fst)]
  let s := fun d : G.Dart => d.fst
  let t := fun d : G.Dart => d.snd
  constructor
  · rintro ⟨c, ok⟩
    obtain ⟨P, sep⟩ := (indexed_palette_iff s t k).mp ⟨c, fun e f link => @ok e f link⟩
    exact pack G P (fun {x y} edge => sep ⟨(x, y), edge⟩)
  · intro col; let c := col.toColoring (α := Layer k) (layer_card k).ge
    obtain ⟨f, ok⟩ := (indexed_palette_iff s t k).mpr ⟨fun v => (c v).val, fun e =>
      layer_sep (c.valid e.adj).symm⟩
    exact ⟨f, fun {_ _} => ok _ _⟩

/-- **Poljak–Rödl chromatic-number threshold.** The undirected arc graph has chromatic number
at most `k` precisely when the original chromatic number is at most `k.choose (k/2)`.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 2, p. 2](https://arxiv.org/pdf/1610.01259#page=2). -/
public theorem chromatic_threshold (G : SimpleGraph V) (k : ℕ) :
    (onDarts G).chromaticNumber ≤ k ↔ G.chromaticNumber ≤ capacity k := by
  rw [SimpleGraph.chromaticNumber_le_iff_colorable, SimpleGraph.chromaticNumber_le_iff_colorable,
    symmetric_iff]


private lemma cap_mono : Monotone capacity := by
  apply monotone_nat_of_le_succ; intro k
  exact (Nat.choose_le_choose _ (Nat.le_succ k)).trans (Nat.choose_le_middle _ _)

private lemma enough (n : ℕ) : n ≤ capacity n := by
  simpa [capacity] using Nat.choose_le_middle 1 n

/-- **Inverse middle-layer capacity.** The least number of arc colors whose Boolean middle
layer can encode `n` ordinary colors. In particular it takes both zero and one to zero.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 2, p. 2](https://arxiv.org/pdf/1610.01259#page=2). -/
@[expose] public def inverseCapacity (n : ℕ) : ℕ :=
  (insert n ((range n).filter fun k => n ≤ capacity k)).min' (insert_nonempty ..)

private lemma inverse_le (n k : ℕ) : inverseCapacity n ≤ k ↔ n ≤ capacity k := by
  let s := insert n ((range n).filter fun j => n ≤ capacity j)
  have mem : inverseCapacity n ∈ s := min'_mem ..
  constructor
  · intro h; apply le_trans _ (cap_mono h); rcases mem_insert.mp mem with eq | ok
    · rw [eq]; exact enough n
    · exact (mem_filter.mp ok).2
  · intro ok; by_cases lt : k < n
    · exact min'_le s _ (mem_insert_of_mem (mem_filter.mpr ⟨mem_range.mpr lt, ok⟩))
    · exact (min'_le s n (mem_insert_self ..)).trans (by omega)

private lemma exact_chi {W : Type*} (G : SimpleGraph W) (m : ℕ)
    (spec : ∀ k, G.Colorable k ↔ m ≤ k) : G.chromaticNumber = m := by
  cases m with
  | zero =>
    exact (SimpleGraph.chromaticNumber_le_iff_colorable.mpr ((spec 0).mpr le_rfl)).antisymm
      (by simp)
  | succ m =>
    exact SimpleGraph.chromaticNumber_eq_iff_colorable_not_colorable.mpr
      ⟨(spec _).mpr le_rfl, fun h => Nat.not_succ_le_self _ ((spec _).mp h)⟩

/-- **Exact chromatic number of the bidirected arc graph.** If the original graph has finite
chromatic number `n`, the arc graph has chromatic number exactly the least `k` with
`n ≤ k.choose (k/2)`. The graph can have any number of vertices.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 2, p. 2](https://arxiv.org/pdf/1610.01259#page=2), crediting Poljak and Rödl. -/
public theorem symmetric_number (G : SimpleGraph V) {n : ℕ} (h : G.chromaticNumber = n) :
    (onDarts G).chromaticNumber = inverseCapacity n := by
  apply exact_chi; intro k
  rw [symmetric_iff, ← SimpleGraph.chromaticNumber_le_iff_colorable, h, Nat.cast_le, inverse_le]

/-- **Infinite chromatic number of a bidirected arc graph.** The arc graph admits no finite
coloring exactly when the original graph admits none. In this case there is no least natural
number at the binomial threshold: the Mathlib chromatic numbers on both sides are infinite.

Source: consequence of the finite-color criterion of Poljak and Rödl, as stated by
Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 2, p. 2](https://arxiv.org/pdf/1610.01259v1#page=2). -/
public theorem symmetric_infinite (G : SimpleGraph V) :
    (onDarts G).chromaticNumber = ⊤ ↔ G.chromaticNumber = ⊤ := by
  apply not_iff_not.mp
  change (onDarts G).chromaticNumber ≠ ⊤ ↔ G.chromaticNumber ≠ ⊤
  rw [SimpleGraph.chromaticNumber_ne_top_iff_exists,
    SimpleGraph.chromaticNumber_ne_top_iff_exists]
  exact ⟨fun ⟨k,h⟩ => ⟨_, (symmetric_iff ..).mp h⟩,
    fun ⟨n,h⟩ => ⟨n, (symmetric_iff ..).mpr (h.mono (enough n))⟩⟩

/-- **Extracting an arc color from palettes.** Give an arc the least color in the head's
palette that is absent from the tail's. The separation hypothesis ensures this is defined,
including when some individual vertices have empty palettes.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, proof of Lemma 4, p. 5](https://arxiv.org/pdf/1610.01259#page=5), for the witness construction; the least-color choice makes it executable. -/
@[expose] public def pickColor (D : Digraph V) {k : ℕ} (P : V → Finset (Fin k))
    (sep : ∀ ⦃x y⦄, D.Adj x y → ¬P y ⊆ P x) (e : Arc D) : Fin k :=
  (P e.val.2 \ P e.val.1).min' (sdiff_nonempty.mpr (sep e.prop))

/-- **The extracted colors are proper.** At the common vertex of two consecutive arcs the
first color is in its palette while the second one is outside; they therefore differ.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, proof of Lemma 4, p. 5](https://arxiv.org/pdf/1610.01259#page=5), specialized to colors. -/
public theorem pickColor_valid (D : Digraph V) {k : ℕ} (P : V → Finset (Fin k))
    (sep : ∀ ⦃x y⦄, D.Adj x y → ¬P y ⊆ P x) {e f : Arc D} (h : (delta D).Adj e f) :
    pickColor D P sep e ≠ pickColor D P sep f := by
  have mem (i : Arc D) : pickColor D P sep i ∈ P i.val.2 \ P i.val.1 := min'_mem ..
  intro eq; exact (mem_sdiff.mp (mem f)).2 (eq ▸ (show e.val.2 = f.val.1 from h) ▸
    (mem_sdiff.mp (mem e)).1)

/-- **Shift graph of increasing pairs.** Its vertices are the ordered pairs `i < j < n` and
edges join `(i,j)` to `(j,l)` for `i < j < l`, disregarding direction. This is the ordinary
arc graph of the transitive tournament, not of a bidirected clique.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=1), for the transitive-tournament arc construction. -/
@[expose] public def shiftGraph (n : ℕ) :
    SimpleGraph (Arc (Digraph.mk (· < ·) : Digraph (Fin n))) :=
  SimpleGraph.fromRel (delta (Digraph.mk (· < ·) : Digraph (Fin n))).Adj

/-- **Binary palettes for shift graphs.** Label a vertex by the positions of the set bits of
its index below `k`. This supplies explicit palettes without a linear extension of the
Boolean lattice.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=1), for the arc construction; the binary witness is derived here. -/
@[expose] public def binaryPalette (k v : ℕ) : Finset (Fin k) :=
  univ.filter (fun i => v.testBit i.val)

/-- **Increasing indices gain a bit.** If `u < v < 2^k`, the `k`-bit palette of `v` is not
contained in that of `u`. Selecting a gained bit colors the corresponding shift-graph vertex.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=1), for the graph; this is the binary construction. -/
public theorem binary_gain {k u v : ℕ} (uv : u < v) (bound : v < 2 ^ k) :
    ¬binaryPalette k v ⊆ binaryPalette k u := by
  intro sub; apply Nat.not_le_of_gt uv; apply Nat.le_of_testBit; intro i bit
  have lt : i < k := by
    by_contra! le
    exact (Nat.not_le_of_gt bound) ((Nat.pow_le_pow_right (by decide : 0 < 2) le).trans
      (Nat.ge_two_pow_of_testBit bit))
  exact (mem_filter.mp (sub (mem_filter.mpr ⟨mem_univ (⟨i, lt⟩ : Fin k), bit⟩))).2

/-- **Sharp shift-graph threshold.** The shift graph on increasing pairs from `n` vertices
is `k`-colorable precisely for `n ≤ 2^k`. Necessity counts distinct incoming palettes;
sufficiency uses the differing bits of the endpoint indices.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, Theorem 1(i), pp. 1–2](https://arxiv.org/pdf/1610.01259#page=2), for the general lower bound and transitive tournament example; the sharp upper bound here uses binary palettes. -/
public theorem shift_iff (n k : ℕ) : (shiftGraph n).Colorable k ↔ n ≤ 2 ^ k := by
  let D : Digraph (Fin n) := ⟨(· < ·)⟩
  have irr (e : Arc D) : ¬(delta D).Adj e e := fun eq => (not_lt_of_ge (le_of_eq eq)) e.prop
  rw [shiftGraph, simple_iff _ irr, palette_iff]
  constructor
  · rintro ⟨P, sep⟩
    have inj : Injective P := by
      intro x y eq; by_contra ne; rcases lt_or_gt_of_ne ne with lt | gt
      · exact sep (show D.Adj x y from lt) eq.ge
      · exact sep (show D.Adj y x from gt) eq.le
    simpa using Fintype.card_le_of_injective P inj
  · intro le; exact ⟨fun x => binaryPalette k x.val, fun {x y} edge =>
      binary_gain (show x.val < y.val from edge) (y.isLt.trans_le le)⟩

/-- **Chromatic number of the shift graph.** It is the ceiling of the base-two logarithm of
`n`, with value zero for both `n = 0` and `n = 1`, when there are no increasing pairs.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, pp. 1–2](https://arxiv.org/pdf/1610.01259#page=1), for the transitive tournament construction; the value follows from the sharp threshold. -/
public theorem shift_number (n : ℕ) : (shiftGraph n).chromaticNumber = Nat.clog 2 n :=
  exact_chi _ _ fun k => (shift_iff n k).trans (Nat.clog_le_iff_le_pow (by decide)).symm


/-- **Triangle-freeness of the shift graph.** Three increasing pairs cannot be mutually
consecutive. Thus the exact logarithmic chromatic numbers are attained by triangle-free
graphs; the color demand does not come from a large clique.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§1, p. 1](https://arxiv.org/pdf/1610.01259#page=1), for the shift construction and its short-odd-cycle behavior; the triangle case is proved directly. -/
public theorem shift_triangle_free (n : ℕ) : (shiftGraph n).CliqueFree 3 := by
  intro S tri
  obtain ⟨x, y, z, xy, xz, yz, _⟩ := SimpleGraph.is3Clique_iff.mp tri
  have split {u v} (a : (shiftGraph n).Adj u v) :
      u.val.2 = v.val.1 ∨ v.val.2 = u.val.1 := a.2
  have ax : x.val.1 < x.val.2 := x.prop
  have ay : y.val.1 < y.val.2 := y.prop
  have az : z.val.1 < z.val.2 := z.prop
  rcases split xy with q | q <;> rcases split xz with r | r <;> rcases split yz with s | s <;>
    omega

/-- **Finite palette verifier.** Check the directed separation condition on each arc of a
finite digraph. The certificate has one subset per original vertex, rather than one color per
arc-graph vertex.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259#page=5), for the witness principle. -/
@[expose] public def verify [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (P : V → Finset (Fin k)) : Bool := decide (∀ x y, D.Adj x y → ¬P y ⊆ P x)

/-- **Certified coloring from a checked palette table.** When the table passes, it gives a
proper coloring of the directed arc graph. On an individual arc the witness color can be
read off using `pickColor`.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, proof of Lemma 4, p. 5](https://arxiv.org/pdf/1610.01259#page=5). -/
public theorem certified [Fintype V] (D : Digraph V) [DecidableRel D.Adj] {k : ℕ}
    (P : V → Finset (Fin k)) (pass : verify D P = true) : Colorable (delta D) k := by
  have ok : ∀ x y, D.Adj x y → ¬P y ⊆ P x := of_decide_eq_true pass
  exact (palette_iff ..).mpr ⟨P, fun {_ _} => ok _ _⟩

/-- **Finite palette search.** Enumerate the vertex palette tables and test whether one
separates every directed arc. This is an exact decision procedure, not an efficiency claim.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259#page=5); this exhaustive evaluator is derived from separation. -/
@[expose] public def search [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) : Bool := decide (∃ P : V → Finset (Fin k), verify D P = true)

/-- **Correctness of finite arc-colorability search.** Exactly the digraphs whose consecutive
arcs admit the given number of colors have an accepting palette table. This handles a loop
as an obstruction and an empty arc set as colorable even with zero colors.

Source: Rorabaugh–Tardif–Wehlau–Zaguia, [§2.1, Lemma 4, pp. 4–5](https://arxiv.org/pdf/1610.01259#page=5); decidability follows from finite search. -/
public theorem search_spec [Fintype V] [DecidableEq V] (D : Digraph V) [DecidableRel D.Adj]
    (k : ℕ) : search D k = true ↔ Colorable (delta D) k := by
  rw [search, decide_eq_true_eq, palette_iff]; apply exists_congr; intro P
  simp only [verify, decide_eq_true_eq]

end Digraph.ArcColoring
