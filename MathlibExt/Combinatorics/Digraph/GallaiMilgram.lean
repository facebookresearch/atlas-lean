/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Combinatorics.Digraph.PathCover
public import Mathlib.Combinatorics.Digraph.Orientation
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# The Gallai–Milgram path-cover theorem

We keep the order on the vertices of each path during the proof. Among all covers choose one
whose set of initial vertices is inclusion-minimal, and shorten a path at its initial vertex.
-/

public section

namespace Digraph

open MathlibExt.Combinatorics.Digraph.PathCoverWanted

variable {V : Type*}

-- A row explicitly records its initial vertex, so it can never be the empty path.
private abbrev Row (V : Type*) := V × List V
private def row (p : Row V) := p.1 :: p.2
private def vertices (P : List (Row V)) := P.flatMap row
private def starts [DecidableEq V] (P : List (Row V)) := (P.map Prod.fst).toFinset
private def Chains (D : Digraph V) (P : List (Row V)) := ∀ p ∈ P, (row p).IsChain D.Adj

private theorem perm_vertices {P Q : List (Row V)} (h : P.Perm Q) :
    (vertices P).Perm (vertices Q) :=
  h.flatMap fun _ _ ↦ .refl _

private theorem perm_starts [DecidableEq V] {P Q : List (Row V)} (h : P.Perm Q) :
    starts P = starts Q := by ext; simpa [starts] using (h.map Prod.fst).mem_iff

private theorem chains_perm {D : Digraph V} {P Q : List (Row V)} (h : P.Perm Q) (hc : Chains D P) :
    Chains D Q := fun p hp ↦ hc p (h.mem_iff.mpr hp)

private theorem mem_vertices_of_mem_starts [DecidableEq V] {P : List (Row V)} {x : V}
    (hx : x ∈ starts P) : x ∈ vertices P := by
  obtain ⟨p, hp, rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  exact List.mem_flatMap.mpr ⟨p, hp, List.mem_cons_self⟩

-- A competitor may use a different ordering of the same vertices. Nodup is supplied by L.
private def Realizes [DecidableEq V] (D : Digraph V) (L : List V) (E : Finset V) : Prop :=
  ∃ P : List (Row V), Chains D P ∧ (vertices P).Perm L ∧ starts P = E

private theorem realizes_cons [DecidableEq V] {D : Digraph V} {L : List V} {E : Finset V}
    (h : Realizes D L E) (x : V) : Realizes D (x :: L) (insert x E) := by
  obtain ⟨P, hc, hv, rfl⟩ := h
  refine ⟨(x, []) :: P, ?_, hv.cons x, by simp [starts]⟩
  intro p hp
  rcases List.mem_cons.mp hp with rfl | hp
  · exact .singleton _
  · exact hc _ hp

private theorem realizes_prepend [DecidableEq V] {D : Digraph V} {L : List V} {E : Finset V}
    {x y : V} (h : Realizes D L E) (hd : L.Nodup) (hy : y ∈ E) (hxy : D.Adj x y) :
    Realizes D (x :: L) (insert x (E.erase y)) := by
  obtain ⟨P, hc, hv, rfl⟩ := h
  obtain ⟨⟨z, t⟩, hp, heq⟩ := List.mem_map.mp (List.mem_toFinset.mp hy)
  change z = y at heq
  subst z
  let R := P.erase (y, t)
  have hr : P.Perm ((y, t) :: R) := List.perm_cons_erase hp
  have hv' := (perm_vertices hr).symm.trans hv
  have hc' := chains_perm hr hc
  have hn : (y :: (t ++ vertices R)).Nodup := hv'.nodup_iff.mpr hd
  have hyR : y ∉ starts R := fun hm ↦ (List.nodup_cons.mp hn).1
    (List.mem_append_right _ (mem_vertices_of_mem_starts hm))
  refine ⟨(x, y :: t) :: R, ?_, hv'.cons x, ?_⟩
  · intro p hmem
    rcases List.mem_cons.mp hmem with rfl | hmem
    · exact .cons_cons hxy (hc' _ List.mem_cons_self)
    · exact hc' _ (List.mem_cons_of_mem _ hmem)
  · rw [perm_starts hr]
    simp [starts, show y ∉ (R.map Prod.fst).toFinset from hyR]

private def MinimalStarts [DecidableEq V] (D : Digraph V) (P : List (Row V)) : Prop :=
  ∀ F, F ⊂ starts P → ¬Realizes D (vertices P) F

private def Hit (D : Digraph V) (P : List (Row V)) : Prop :=
  ∃ A : Finset V, D.toSimpleGraphInclusive.IsIndepSet A ∧ ∀ p ∈ P, ∃ v ∈ A, v ∈ row p

private theorem minimal_perm [DecidableEq V] {D : Digraph V} {P Q : List (Row V)}
    (hp : P.Perm Q) (hm : MinimalStarts D P) : MinimalStarts D Q := by
  rintro F hF ⟨R, hc, hv, he⟩
  exact hm F (perm_starts hp ▸ hF) ⟨R, hc, hv.trans (perm_vertices hp).symm, he⟩

-- After deleting x, an initial vertex z can be replaced by x; failing that, y can be
-- replaced by x; failing both, x can be reinserted as a singleton. In all three cases
-- a strict improvement downstairs gives a strict improvement upstairs.
private theorem restore_improvement [DecidableEq V] {D : Digraph V} {L : List V} {E F : Finset V}
    {x y z : V} (hd : L.Nodup) (hx : x ∉ E) (hy : y ∈ E)
    (hxz : D.Adj x z) (hxy : D.Adj x y) (hF : F ⊂ insert z E) (h : Realizes D L F) :
    ∃ K, K ⊂ insert x E ∧ Realizes D (x :: L) K := by
  have hsub : F ⊆ insert z E := hF.le
  obtain ⟨w, hw, hnot⟩ := (Finset.ssubset_iff_of_subset hsub).mp hF
  by_cases hzF : z ∈ F
  · have hwE : w ∈ E := (Finset.mem_insert.mp hw).resolve_left (fun he ↦ hnot (he ▸ hzF))
    refine ⟨_, LE.le.ssubset_of_mem_notMem ?_
      (show w ∈ insert x E from Finset.mem_insert_of_mem hwE) ?_, realizes_prepend h hd hzF hxz⟩
    · intro a ha
      rcases Finset.mem_insert.mp ha with rfl | ha
      · exact Finset.mem_insert_self ..
      · have ha' := Finset.mem_insert.mp (hsub (Finset.mem_of_mem_erase ha))
        exact Finset.mem_insert_of_mem (ha'.resolve_left (Finset.mem_erase.mp ha).1)
    · change w ∉ insert x (F.erase z)
      simp only [Finset.mem_insert, Finset.mem_erase, not_or]
      exact ⟨fun he ↦ hx (he ▸ hwE), fun hh ↦ hnot hh.2⟩
  have hFE : F ⊆ E := fun a ha ↦ (Finset.mem_insert.mp (hsub ha)).resolve_left
    (fun he ↦ hzF (he ▸ ha))
  have hyx : y ≠ x := fun he ↦ hx (he ▸ hy)
  by_cases hyF : y ∈ F
  · exact ⟨_, LE.le.ssubset_of_mem_notMem
      (Finset.insert_subset_insert _ ((Finset.erase_subset _ _).trans hFE))
      (Finset.mem_insert_of_mem hy) (by simp [hyx]), realizes_prepend h hd hyF hxy⟩
  · exact ⟨_, LE.le.ssubset_of_mem_notMem (Finset.insert_subset_insert _ hFE)
      (Finset.mem_insert_of_mem hy) (by simp [hyx, hyF]), realizes_cons h x⟩

private theorem hit_of_minimal [DecidableEq V] (D : Digraph V) (P : List (Row V))
    (hc : Chains D P) (hd : (vertices P).Nodup) (hm : MinimalStarts D P) : Hit D P := by
  classical
  by_cases hi : D.toSimpleGraphInclusive.IsIndepSet (starts P)
  · exact ⟨starts P, hi, fun p hp ↦ ⟨p.1, List.mem_toFinset.mpr (List.mem_map.mpr ⟨p, hp, rfl⟩),
      List.mem_cons_self⟩⟩
  obtain ⟨x, hx, y, hy, hne, hxy⟩ : ∃ x ∈ starts P, ∃ y ∈ starts P, x ≠ y ∧ D.Adj x y := by
    rw [SimpleGraph.isIndepSet_iff] at hi
    simp only [Set.Pairwise, Finset.mem_coe, not_forall, exists_prop, not_not] at hi
    obtain ⟨a, ha, b, hb, hab, he⟩ := hi
    rcases (SimpleGraph.fromRel_adj _ _ _ |>.mp he).2 with h | h
    · exact ⟨a, ha, b, hb, hab, h⟩
    · exact ⟨b, hb, a, ha, hab.symm, h⟩
  obtain ⟨⟨a, t⟩, hp, ha⟩ := List.mem_map.mp (List.mem_toFinset.mp hx)
  change a = x at ha
  subst a
  let R := P.erase (x, t)
  let Q := (x, t) :: R
  have hr : P.Perm Q := List.perm_cons_erase hp
  have hE : starts P = insert x (starts R) := (perm_starts hr).trans (by simp [Q, starts])
  have hyR := (Finset.mem_insert.mp (hE ▸ hy)).resolve_left hne.symm
  have hlen := (perm_vertices hr).length_eq
  have hvalid := chains_perm hr hc
  have hmin := minimal_perm hr hm
  have hn : (x :: (t ++ vertices R)).Nodup := (perm_vertices hr).nodup_iff.mp hd
  have hxR : x ∉ starts R := fun h ↦ (List.nodup_cons.mp hn).1
    (List.mem_append_right _ (mem_vertices_of_mem_starts h))
  have hcR : Chains D R := fun p hp ↦ hvalid p (List.mem_cons_of_mem _ hp)
  suffices h : Hit D Q by
    obtain ⟨A, hA, hhit⟩ := h
    exact ⟨A, hA, fun p hp ↦ hhit _ (hr.mem_iff.mp hp)⟩
  cases t with
  | nil =>
    have hR : Realizes D (vertices R) (starts R) := ⟨R, hcR, .refl _, rfl⟩
    have hh := realizes_prepend hR (List.nodup_cons.mp hn).2 hyR hxy
    apply False.elim (hmin _ ?_ hh)
    change insert x ((starts R).erase y) ⊂ starts ((x, []) :: R)
    rw [show starts ((x, []) :: R) = insert x (starts R) by simp [starts]]
    exact LE.le.ssubset_of_mem_notMem (Finset.insert_subset_insert _ (Finset.erase_subset ..))
      (Finset.mem_insert_of_mem hyR) (by simp [hne.symm])
  | cons z t =>
    let Q' := (z, t) :: R
    have hcpath : (x :: z :: t).IsChain D.Adj := hvalid _ List.mem_cons_self
    have hc' : Chains D Q' := by
      intro p hp
      rcases List.mem_cons.mp hp with rfl | hp
      · exact hcpath.tail
      · exact hcR p hp
    have hd' : (vertices Q').Nodup := (List.nodup_cons.mp hn).2
    have hm' : MinimalStarts D Q' := by
      intro F hF h
      rw [show starts Q' = insert z (starts R) by simp [Q', starts]] at hF
      obtain ⟨K, hK, hQ⟩ := restore_improvement hd' hxR hyR hcpath.rel hxy hF h
      exact hmin K (by simpa [Q, starts] using hK) hQ
    have hlt : (vertices Q').length < (vertices P).length := by
      rw [hlen]; simp [Q, Q', vertices, row]
    obtain ⟨A, hA, hhit⟩ := hit_of_minimal D Q' hc' hd' hm'
    refine ⟨A, hA, ?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · obtain ⟨v, hv, hv'⟩ := hhit _ List.mem_cons_self
      exact ⟨v, hv, List.mem_cons_of_mem _ hv'⟩
    · exact hhit _ (List.mem_cons_of_mem _ hp)
termination_by (vertices P).length
decreasing_by exact hlt

/-- **Independent representatives for a directed path cover.** In a finite digraph $D$, there is a
partition of the vertices into directed paths with a choice of one vertex on each path such that
no arc of $D$ joins two distinct chosen vertices in either direction.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Theorem 2.5.1 (Gallai–Milgram), p. 55
([Chapter 2](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch2.pdf)). -/
theorem exists_pathCover_independent_representatives (D : Digraph V) [Finite V] :
    ∃ P : Finset (Finset V), IsPathCover D P ∧ ∃ f : P → V,
      (∀ p, f p ∈ p.val) ∧ D.toSimpleGraphInclusive.IsIndepSet (Set.range f) := by
  classical
  let _ := Fintype.ofFinite V
  let L := (Finset.univ : Finset V).toList
  let HasSize (n : ℕ) := ∃ E : Finset V, E.card = n ∧ Realizes D L E
  have hex : ∃ n, HasSize n := by
    let P : List (Row V) := L.map fun v ↦ (v, [])
    refine ⟨_, starts P, rfl, P, ?_, ?_, rfl⟩
    · intro p hp
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hp
      exact .singleton _
    · simp [vertices, P, row, List.flatMap_map]
  obtain ⟨E, hsize, P, hc, hv, he⟩ := Nat.find_spec hex
  have hd : (vertices P).Nodup := hv.nodup_iff.mpr Finset.univ.nodup_toList
  have hmin : MinimalStarts D P := by
    rintro F hF ⟨Q, hcQ, hvQ, heQ⟩
    exact Nat.find_min hex (hsize ▸ he ▸ Finset.card_lt_card hF)
      ⟨F, rfl, Q, hcQ, hvQ.trans hv, heQ⟩
  obtain ⟨A, hA, hhit⟩ := hit_of_minimal D P hc hd hmin
  -- Forget the ordering on each path, retaining the independent representatives.
  let block (p : Row V) := (row p).toFinset
  let C := (P.map block).toFinset
  have memC {s} : s ∈ C ↔ ∃ p ∈ P, block p = s := by simp [C]
  have hflat := List.nodup_flatMap.mp hd
  have hC : IsPathCover D C := by
    refine ⟨?_, ?_, ?_⟩
    · intro s hs
      obtain ⟨p, hp, rfl⟩ := memC.mp hs
      exact ⟨⟨row p, hflat.1 p hp, hc p hp, List.cons_ne_nil p.1 p.2, rfl⟩,
        p.1, List.mem_toFinset.mpr List.mem_cons_self⟩
    · intro s hs t ht hst
      obtain ⟨p, hp, rfl⟩ := memC.mp hs
      obtain ⟨q, hq, rfl⟩ := memC.mp ht
      let _ : Std.Symm (Function.onFun List.Disjoint (@row V)) := ⟨fun _ _ h ↦ h.symm⟩
      have hdis := hflat.2.forall hp hq (fun heq ↦ hst (congrArg block heq))
      exact Finset.disjoint_left.mpr fun _ ha hb ↦
        hdis (List.mem_toFinset.mp ha) (List.mem_toFinset.mp hb)
    · intro x
      obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp (hv.mem_iff.mpr (show x ∈ L by simp [L]))
      exact ⟨block p, memC.mpr ⟨p, hp, rfl⟩, List.mem_toFinset.mpr hx⟩
  have hexRep (s : C) : ∃ v ∈ A, v ∈ s.val := by
    obtain ⟨p, hp, heq⟩ := memC.mp s.property
    obtain ⟨v, hA, hrow⟩ := hhit p hp
    exact ⟨v, hA, heq ▸ List.mem_toFinset.mpr hrow⟩
  choose f hfA hfp using hexRep
  exact ⟨C, hC, f, hfp, (D.toSimpleGraphInclusive.isIndepSet_iff).mpr
    ((D.toSimpleGraphInclusive.isIndepSet_iff.mp hA).mono (fun _ ⟨s, he⟩ ↦ he ▸ hfA s))⟩

/-- **Independence bound for a directed path cover.** For a finite digraph $D$, the minimum
number of vertex-disjoint directed paths covering its vertices is at most the independence number
of the simple graph obtained by forgetting arc directions and loops.

Source: Reinhard Diestel, *Graph Theory*, 6th ed., Theorem 2.5.1, p. 55 (cardinality consequence)
([Chapter 2](https://www.math.uni-hamburg.de/home/diestel/books/graph.theory/preview/Ch2.pdf)). -/
theorem minPathCoverSize_le_indepNum (D : Digraph V) [Fintype V] :
    minPathCoverSize D ≤ D.toSimpleGraphInclusive.indepNum := by
  classical
  obtain ⟨P, hP, f, hf, hi⟩ := D.exists_pathCover_independent_representatives
  have hinj : Function.Injective f := by
    intro p q he
    by_contra hne
    exact Finset.disjoint_left.mp (hP.2.1 p p.property q q.property (fun h ↦ hne (Subtype.ext h)))
      (hf p) (he ▸ hf q)
  let A := Finset.univ.image f
  have hA : (A : Set V) = Set.range f := by ext; simp [A]
  have hind : D.toSimpleGraphInclusive.IsIndepSet (A : Set V) := hA ▸ hi
  have hcard : A.card = P.card := by
    dsimp only [A]
    rw [Finset.card_image_of_injective _ hinj, Finset.card_univ, Fintype.card_coe]
  exact (minPathCoverSize_le_card D hP).trans (hcard ▸ hind.card_le_indepNum)

end Digraph
