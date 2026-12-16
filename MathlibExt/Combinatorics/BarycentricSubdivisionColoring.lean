/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.AlgebraicTopology.SimplicialComplex.Pseudomanifold
public import Mathlib.Combinatorics.SimpleGraph.Coloring.Vertex
public import Mathlib.Order.Preorder.Chain

/-!
# Coloring iterated barycentric subdivisions

In the abstract barycentric subdivision, a vertex is a nonempty face of the old complex,
and a simplex is a nonempty chain of such faces ordered by inclusion. Iterating this
construction on the full simplex with $k$ vertices gives a complex with a proper
$k$-coloring on every face, including all faces of its one-skeleton.
-/

@[expose] public section

namespace AbstractSimplicialComplex

universe u

variable {V : Type u}

/-- **Abstract barycentric subdivision.** A vertex represents a nonempty face of $K$, and the
faces of the subdivision are the nonempty finite inclusion chains of these vertices.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, pp. 109–110. In the geometric simplex construction, vertices are barycenters and maximal
chains of nested faces determine child simplices. Using all nonempty face chains of an arbitrary
abstract complex as its subdivision is the definition made here. -/
def barycentricSubdivision (K : AbstractSimplicialComplex V) :
    AbstractSimplicialComplex K.faces where
  faces := {s | s.Nonempty ∧ IsChain (· ≤ ·) (s : Set K.faces)}
  isRelLowerSet_faces := fun {_} hs => ⟨hs.1, fun _ hsub hne => ⟨hne, hs.2.mono hsub⟩⟩
  singleton_mem v := by simp

/-- **Iterated abstract barycentric subdivision.** Stage $0$ is $K$, and stage $m+1$ is the
face-chain complex of stage $m$. The vertex type is recorded together with each stage because
a new vertex represents a whole face of the preceding stage.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Lemma 5.4.5 and Corollary 5.4.6, pp. 109–111, iterate subdivisions of a geometric simplex.
The recursion on an arbitrary abstract complex, carrying its vertex type at each stage, is defined
here. -/
def iteratedBarycentricSubdivision (K : AbstractSimplicialComplex V) :
    ℕ → (Σ W : Type u, AbstractSimplicialComplex W)
  | 0 => ⟨V, K⟩
  | m + 1 =>
    let L := (iteratedBarycentricSubdivision K m).2
    ⟨L.faces, L.barycentricSubdivision⟩

/-- **Coloring by face dimension.** If every face of $K$ has at most $k$ vertices, assigning
its dimension $|F|-1$ to the vertex representing $F$ gives a $k$-coloring injective on each
face of the abstract barycentric subdivision.

Source: Karlin and Peres, [*Game Theory, Alive*](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf),
authors' version of December 13, 2016, §5.4, p. 111, dimension coloring from the proof of
Corollary 5.4.6, proved here for any abstract complex of bounded face size. -/
theorem exists_dimension_coloring (K : AbstractSimplicialComplex V) {k : ℕ}
    (hK : ∀ s ∈ K, s.card ≤ k) :
    ∃ c : K.faces → Fin k, (∀ F, (c F).val = F.val.card - 1) ∧
      ∀ s ∈ K.barycentricSubdivision, Set.InjOn c (s : Set K.faces) := by
  have hpos (F : K.faces) : 0 < F.val.card :=
    Finset.card_pos.mpr (K.isRelLowerSet_faces F.property).1
  let c (F : K.faces) : Fin k :=
    ⟨F.val.card - 1, Nat.lt_of_lt_of_le (Nat.sub_lt (hpos F) Nat.zero_lt_one) (hK _ F.property)⟩
  refine ⟨c, fun _ => rfl, fun s hs F hF G hG he => ?_⟩
  have hd : F.val.card - 1 = G.val.card - 1 := congrArg Fin.val he
  have hc : F.val.card = G.val.card := by have := hpos F; have := hpos G; omega
  have hchain : IsChain (· ≤ ·) (s : Set K.faces) := hs.2
  rcases hchain.total hF hG with h | h
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hc.ge)
  · exact Subtype.ext (Finset.eq_of_subset_of_card_le h hc.le).symm

private lemma iterated_face_coloring (k m : ℕ) :
    let L := (⊤ : AbstractSimplicialComplex (Fin k)).iteratedBarycentricSubdivision m
    ∃ c : L.1 → Fin k, ∀ s ∈ L.2, Set.InjOn c (s : Set L.1) := by
  induction m with
  | zero => exact ⟨id, fun _ _ => Function.injective_id.injOn⟩
  | succ m ih =>
    let L := ((⊤ : AbstractSimplicialComplex (Fin k)).iteratedBarycentricSubdivision m).2
    obtain ⟨c, hc⟩ := ih
    have hcard (s : Finset _) (hs : s ∈ L) : s.card ≤ k := by
      simpa using Finset.card_le_card_of_injOn (t := Finset.univ) c (fun _ _ => Finset.mem_univ _)
        (hc s hs)
    obtain ⟨c', _, hc'⟩ := L.exists_dimension_coloring hcard
    exact ⟨c', hc'⟩

open scoped Classical in
/-- **Proper coloring of every iterated barycentric subdivision of a simplex.** For all $k$
and $m$, the one-skeleton after $m$ barycentric subdivisions of the full simplex on $k$
vertices has a coloring with $k$ colors that is injective on the vertices of every face.

Source: A. R. Karlin and Y. Peres, *Game Theory, Alive*,
[author draft](https://homes.cs.washington.edu/~karlin/GameTheoryBook.pdf), 13 December 2016,
§5.4, Corollary 5.4.6, p. 111, colors the one-skeleton of an iteratively subdivided geometric
simplex on $k$ vertices with $k$ colors. The face-chain version for all natural $k,m$, including
the empty vertex type and the unsubdivided stage, is proved here without a realization theorem. -/
theorem exists_coloring_iteratedBarycentricSubdivision_simplex (k m : ℕ) :
    let L := (⊤ : AbstractSimplicialComplex (Fin k)).iteratedBarycentricSubdivision m
    ∃ c : L.2.toPreAbstractSimplicialComplex.oneSkeleton.Coloring (Fin k),
      ∀ s ∈ L.2, Set.InjOn c (s : Set L.1) := by
  obtain ⟨c, hc⟩ := iterated_face_coloring k m
  refine ⟨SimpleGraph.Coloring.mk c (fun {x y} hxy he => ?_), hc⟩
  exact hxy.1 (hc {x, y} hxy.2 (by simp) (by simp) he)

end AbstractSimplicialComplex
