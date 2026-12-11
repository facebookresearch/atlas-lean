/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.RotationMap
public import Mathlib.Combinatorics.SimpleGraph.Bipartite
public import Mathlib.Data.Fintype.Sum

/-!
# Labeled bipartite and ordinary vertex expansion

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1, Definitions 4.1 and 4.3, pp. 81–82; §4.5, Problem 4.1, p. 121. The problem asks for
equivalence of explicit families up to constants. This formalization proves finite rotation and
counting identities for the two transformations, including the separate holding label for literal
nonbipartiteness, not a uniform family construction time.
-/

public section

namespace MathlibExt.Combinatorics.BipartiteTransfer

open Finset Matrix RotationMap

variable {X Y K : Type*}

/-- **Distinct neighbors reached by a set of sources.**
Given a finite label type, a decidable target equality and an endpoint evaluator on labeled
source ports, take the image of all ports above the finite source set. Parallel labels count
only once in this support, and a reached source vertex is not removed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. Ordinary and left-sided vertex expansion both use
neighbor support. Here the same image operation handles either side. -/
@[expose] def neighbors [Fintype K] [DecidableEq Y] (f : X × K → Y) (S : Finset X) : Finset Y :=
  (S ×ˢ univ).image f

private lemma mem_neighbors [Fintype K] [DecidableEq Y] (f : X × K → Y) (S : Finset X) (y : Y) :
    y ∈ neighbors f S ↔ ∃ x ∈ S, ∃ k, f (x, k) = y := by
  simp [neighbors, mem_image, Prod.exists]

/-- **Vertex expansion at a real cutoff.**
For finitely many labels and decidable target equality, every finite source set of size at
most $t$ must reach at least $a$ times its size in distinct targets. The cutoff can be $αN$
without rounding choices; in the bipartite interpretation $N$ counts vertices on one side.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.1.1, Definitions 4.1 and 4.3, pp. 81–82. This uses the book’s unnormalized neighbor count, not
edge conductance or expansion of the external neighborhood. -/
@[expose] def Expands [Fintype K] [DecidableEq Y] (f : X × K → Y) (t a : ℝ) : Prop :=
  ∀ S : Finset X, S.card ≤ t → a * S.card ≤ (neighbors f S).card

/-- **Two copies with opposite port directions.**
Given a bijection of the left and right ports, with the same label type $K$ on either side,
the rotation on $X⊕Y$ follows the bijection on the left and its inverse on the right. Each
call returns the port label to traverse back, even if several edges have the same endpoints.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for bipartite-ordinary transfer. This labeled realization uses a
single port evaluation in the given direction. -/
@[expose] def tagged (P : (X × K) ≃ (Y × K)) : RotationMap (X ⊕ Y) K where
  rot
    | (.inl x, k) => let q := P (x, k); (.inr q.1, q.2)
    | (.inr y, k) => let q := P.symm (y, k); (.inl q.1, q.2)
  rot_rot := by rintro ⟨x | y, k⟩ <;> simp

/-- **Ports of the bipartite double cover of an undirected rotation.**
Use two copies of the vertex set and the original label set. The left-to-right port map is
the original rotation, and it also serves as its inverse. Thus the degree stays $D$ and loops
become cross edges between the two copies, not loops of the cover.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121. This labeled double cover gives the ordinary-to-bipartite direction;
its sides each have the original number of vertices. -/
@[expose] def doublePorts (G : RotationMap X K) : (X × K) ≃ (X × K) :=
  ⟨G.rot, G.rot, G.rot_rot, G.rot_rot⟩

/-- **Neighbor support of a mixed set in the tagged graph.**
For a port bijection $P$, finite labels and decidable equality on both sides, the neighbors of
$S$ on the left and $T$ on the right form a disjoint sum: the left component is the inverse
neighborhood of $T$ and the right component is the forward neighborhood of $S$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for a left-set expansion transfer. The exact identity for mixed
sets is shown here using both port directions. -/
theorem tagged_neighbors [Fintype K] [DecidableEq X] [DecidableEq Y] (P : (X × K) ≃ (Y × K))
    (S : Finset X) (T : Finset Y) :
    neighbors (fun p ↦ ((tagged P).rot p).1) (S.disjSum T) =
      (neighbors (fun p ↦ (P.symm p).1) T).disjSum (neighbors (fun p ↦ (P p).1) S) := by
  ext z; cases z <;> simp [mem_neighbors, Sum.exists, tagged]

/-- **The cover preserves vertex expansion without changing the per-side cutoff.**
For finite labels, decidable vertex equality and real parameters $t,a$, the double cover's
left-to-right expansion at $(t,a)$ is precisely the original rotation's. Moreover the tagged
cover, as a graph on both copies, expands every mixed set of total size at most $t$ if the
original does. The latter cutoff is $t$, not $2t$.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks about $N$ vertices per side. Here the per-side identification is
exact; the mixed-set statement follows by disjointness. -/
theorem double_expansion [Fintype K] [DecidableEq X] (G : RotationMap X K) (t a : ℝ) :
    (Expands (fun p ↦ ((doublePorts G) p).1) t a ↔ Expands (fun p ↦ (G.rot p).1) t a) ∧
    (Expands (fun p ↦ (G.rot p).1) t a →
      Expands (fun p ↦ ((tagged (doublePorts G)).rot p).1) t a) := by
  refine ⟨Iff.rfl, fun h U hU ↦ ?_⟩
  have hc := card_toLeft_add_card_toRight (u := U)
  have hl := h U.toLeft ((Nat.cast_le.mpr (by omega)).trans hU)
  have hr := h U.toRight ((Nat.cast_le.mpr (by omega)).trans hU)
  rw [← toLeft_disjSum_toRight (u := U), tagged_neighbors, card_disjSum, card_disjSum]
  push_cast; rw [mul_add]; exact add_le_add hl hr |>.trans_eq (add_comm _ _)

/-- **Agreement with the simple-graph double cover.**
Assume that the endpoints of a labeled rotation give exactly the adjacency relation of a
simple graph $J$. After tagging, existence of a port from $s$ to $t$ is exactly adjacency
in the ordinary simple-graph double cover of $J$. This forgets parallel labels and does not
represent looped input by a loopless simple graph.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for graph transformations. This compatibility with the
simple-graph cover is proved here for loopless support. -/
theorem double_simple_support (G : RotationMap X K) (J : SimpleGraph X)
    (hs : ∀ x y, (∃ k, (G.rot (x, k)).1 = y) ↔ J.Adj x y) (s t : X ⊕ X) :
    (∃ k, ((tagged (doublePorts G)).rot (s, k)).1 = t) ↔ J.bipartiteDoubleCover.Adj s t := by
  cases s <;> cases t <;> simp [tagged, doublePorts, SimpleGraph.bipartiteDoubleCover, hs]

/-- **Both orientations on identified sides.**
Given a port bijection $P:X×K≃Y×K$ and any side identification $e:X≃Y$, the rotation on $X$
uses labels $K⊕K$. A forward label applies $P$ and identifies its target by $e^{-1}$; a
backward label first applies $e$ and then $P^{-1}$. The return label has opposite tag.
Each direction uses one port call, counting tagged incidences rather than distinct targets.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, allows changes in degree. This construction supplies the reverse
incidences explicitly, retaining loops and parallel ports. -/
@[expose] def identify (P : (X × K) ≃ (Y × K)) (e : X ≃ Y) : RotationMap X (K ⊕ K) where
  rot
    | (x, .inl k) => let q := P (x, k); (e.symm q.1, .inr q.2)
    | (x, .inr l) => let q := P.symm (e x, l); (q.1, .inl q.2)
  rot_rot := by rintro ⟨x, k | l⟩ <;> simp

/-- **The ordinary neighbor support after identification.**
For finite labels, decidable equality on both sides, any identification $e:X≃Y$ and any
finite $S⊆X$, the ordinary neighbor set is the union of the transported forward support
$e^{-1}(N_P(S))$ and the backward support $N_{P^{-1}}(e(S))$. The union may overlap.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for the reverse transfer. This exact support formula
distinguishes the undirected graph from the one-way identification. -/
theorem identify_neighbors [Fintype K] [DecidableEq X] [DecidableEq Y] (P : (X × K) ≃ (Y × K))
    (e : X ≃ Y) (S : Finset X) : neighbors (fun p ↦ ((identify P e).rot p).1) S =
      (neighbors (fun p ↦ (P p).1) S).map e.symm.toEmbedding ∪
        neighbors (fun p ↦ (P.symm p).1) (S.map e.toEmbedding) := by
  ext z; simp only [identify, mem_neighbors, Sum.exists, Equiv.symm_apply_eq, mem_union,
    mem_map_equiv, Equiv.symm_symm]
  constructor
  · rintro ⟨x, hx, h | h⟩
    · exact .inl ⟨x, hx, h⟩
    · exact .inr ⟨e x, by simpa using hx, h⟩
  · rintro (⟨x, hx, h⟩ | ⟨x, hx, h⟩)
    · exact ⟨x, hx, .inl h⟩
    · exact ⟨e.symm x, hx, .inr (by simpa using h)⟩

/-- **Expansion survives symmetrization at degree twice the input degree.**
With finite port labels on both sides, decidable vertex equality and a given identification,
left-to-right vertex expansion at any $(t,a)$ implies ordinary expansion at the same $(t,a)$.
The degree changes from $D=|K|$ to $2D$. No expansion hypothesis on right sets is needed.
For $t=αN$, identification leaves $N$ unchanged, unlike counting both sides of the cover.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for constant-parameter families. The exact degree and preserved
threshold and factor are obtained here for each size. -/
theorem identify_expansion [Fintype K] [DecidableEq X] [DecidableEq Y] (P : (X × K) ≃ (Y × K))
    (e : X ≃ Y) {t a : ℝ} (h : Expands (fun p ↦ (P p).1) t a) :
    Fintype.card (K ⊕ K) = 2 * Fintype.card K ∧
      Expands (fun p ↦ ((identify P e).rot p).1) t a := by
  refine ⟨by simp [two_mul], fun S hs ↦ ?_⟩
  rw [identify_neighbors]
  apply (h S hs).trans; apply Nat.cast_le.mpr
  exact (card_map _).symm.le.trans (card_le_card subset_union_left)

/-- **A sum over the symmetrized ports.**
For finite vertex and label types and decidable vertex equality on $X$, the multiplicity
adjacency action on any real function at $x$ is one sum of $D$ forward contributions and one
sum of $D$ backward contributions. This counts port calls, not the running time of implementing
the supplied side and port bijections or their inverses.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for explicit transformations. This evaluator formula, proved
here, states the dependence on both input oracles. -/
theorem identify_action [Fintype X] [Fintype K] [DecidableEq X] (P : (X × K) ≃ (Y × K))
    (e : X ≃ Y) (f : X → ℝ) (x : X) :
    ((identify P e).adjMatrix *ᵥ f) x =
      (∑ k, f (e.symm (P (x, k)).1)) + ∑ l, f (P.symm (e x, l)).1 := by
  rw [adjMatrix_mulVec_apply, Fintype.sum_sum_type]; rfl

/-- **Materialize a reverse table from forward port evaluations.**
Given a function $f$ on left ports and an enumeration, evaluate $f$ once per entry and store
its answer followed by the input. The second component counts forward evaluations, not time
or the cost of later searching the table. Duplicate inputs are not silently removed.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks about explicit constructions. This preprocessing and its call
count distinguish explicit listing from local inverse access. -/
@[expose] def reverseTable (f : X × K → Y × K) : List (X × K) → List ((Y × K) × (X × K)) × ℕ
  | [] => ([], 0)
  | p :: ps => let t := reverseTable f ps; ((f p, p) :: t.1, t.2 + 1)

private lemma tabulate_spec (f : X × K → Y × K) (ps : List (X × K)) :
    reverseTable f ps = (ps.map (fun p ↦ (f p, p)), ps.length) := by
  induction ps with
  | nil => rfl
  | cons p ps ih => simp [reverseTable, ih]

/-- **Exact cost and correctness of precomputed reverse incidence.**
Let both port systems share a finite label set and let the left vertex set be finite, with
decidable right vertex and label equality. Given a port bijection and a duplicate-free list
containing every left port, the table uses exactly $|X||K|$ forward evaluations. Searching
it by the complete right port recovers its unique left port, including the inverse label.
No constant-time inverse is implied by this fallback.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, asks for explicit family transfer. This finite list-based reverse
oracle and its precise preprocessing count are derived here. -/
theorem reverseTable_correct [Fintype X] [Fintype K] [DecidableEq Y] [DecidableEq K]
    (P : (X × K) ≃ (Y × K)) (ps : List (X × K)) (all : ∀ p, p ∈ ps) (hn : ps.Nodup) :
    (reverseTable P ps).2 = Fintype.card X * Fintype.card K ∧ ∀ q : Y × K,
      ((reverseTable P ps).1.find? (fun entry ↦ decide (entry.1 = q))).map Prod.snd =
        some (P.symm q) := by
  classical
  rw [tabulate_spec]; constructor
  · have hu : ps.toFinset = univ := by ext i; simp [all]
    simp [← List.toFinset_card_of_nodup hn, hu]
  · intro q
    have mem := all (P.symm q); clear all hn
    induction ps with
    | nil => simp at mem
    | cons p ps ih =>
      by_cases h : P p = q
      · have he : p = P.symm q := P.eq_symm_apply.mpr h
        simp [he]
      · have ne : P.symm q ≠ p := fun eq ↦ h (eq ▸ P.apply_symm_apply q)
        simpa [h] using ih (by simpa [ne] using mem)

/-- **A holding label for a literal nonbipartite output.**
For any rotation on $X$ with labels $K$, keep the old labels and add one fixed port at each
vertex. This option is not necessary for vertex expansion itself, but prevents a proper
two-coloring even if an unfavorable side identification produced a bipartite support.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, allows constant changes. A single extra holding label is a
construction used here, not an assumption on the given graphs. -/
@[expose] def withHold (G : RotationMap X K) : RotationMap X (Option K) where
  rot
    | (x, none) => (x, none)
    | (x, some k) => let q := G.rot (x, k); (q.1, some q.2)
  rot_rot := by rintro ⟨x, _ | k⟩ <;> simp [G.rot_rot]

/-- **Identification with a guaranteed odd closed walk.**
Assume the common vertex set is nonempty, the port labels are finite, both sides have
decidable equality, and their labeled bipartite graph has left expansion $(t,a)$. For any
identification the symmetrized graph with one holding label has degree $2D+1$, has the same
cutoff and factor, and admits no coloring by two colors which differ across every port.
The last assertion uses an actual length-one loop rather than a spectral criterion.

Source: Salil P. Vadhan, [*Pseudorandomness*](https://people.seas.harvard.edu/~salil/pseudorandomness/pseudorandomness-published-Dec12.pdf), published December 2012 version,
§4.5, Problem 4.1, p. 121, calls the ordinary target nonbipartite. The extra label makes this
literal for any choice of side bijection. -/
theorem identify_nonbipartite [Nonempty X] [Fintype K] [DecidableEq X] [DecidableEq Y]
    (P : (X × K) ≃ (Y × K)) (e : X ≃ Y) {t a : ℝ} (h : Expands (fun p ↦ (P p).1) t a) :
    let J := withHold (identify P e)
    Fintype.card (Option (K ⊕ K)) = 2 * Fintype.card K + 1 ∧
      Expands (fun p ↦ (J.rot p).1) t a ∧ ¬∃ c : X → Bool, ∀ x k, c x ≠ c (J.rot (x, k)).1 := by
  intro J
  refine ⟨by simp [two_mul], fun S hs ↦ ?_, ?_⟩
  · apply ((identify_expansion P e h).2 S hs).trans; apply Nat.cast_le.mpr; apply card_le_card
    intro x hx; obtain ⟨v, hv, k, hk⟩ := (mem_neighbors ..).mp hx
    exact (mem_neighbors ..).mpr ⟨v, hv, some k, hk⟩
  · rintro ⟨c, hc⟩; obtain ⟨x⟩ := ‹Nonempty X›; exact hc x none rfl

end MathlibExt.Combinatorics.BipartiteTransfer
