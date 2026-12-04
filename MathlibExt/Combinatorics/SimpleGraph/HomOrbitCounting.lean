/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

import Mathlib.Combinatorics.Enumerative.InclusionExclusion
public import MathlibExt.Combinatorics.SimpleGraph.Contraction
public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Rooted graph homomorphism counts

Inclusion–exclusion counts homomorphisms sending at least one vertex of a prescribed set to a
given vertex. Intersections of the root conditions count homomorphisms from graphs obtained by
identifying independent subsets.

The proof is promoted from this repository's FormalizedPapers formalization
`FormalizedPapers.Combinatorics.PaulPenaSeshadhri2022.OrbitCounting.Main` of Lemma 19 of
Daniel Paul-Pena and C. Seshadhri, *A Dichotomy Theorem for Linear Time Homomorphism Orbit
Counting in Bounded Degeneracy Graphs*, arXiv:2211.08605v2.
-/

namespace SimpleGraph

private lemma isIndepSet_of_hom_eqOn {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    {s : Finset V} {v : W}
    (f : H →g G) (hf : ∀ x ∈ s, f x = v) : H.IsIndepSet (s : Set V) := by
  intro x hx y hy _ hxy
  exact G.irrefl (hf x hx ▸ hf y hy ▸ f.map_adj hxy)

open Classical in
private lemma inf'_filter_hom_apply_eq {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (U : Finset (H →g G)) (s : Finset V)
    (hs : s.Nonempty) (v : W) :
    s.inf' hs (fun x => U.filter (fun f => f x = v)) =
      U.filter (fun f => ∀ x ∈ s, f x = v) := by
  ext f
  rw [Finset.mem_inf' hs]
  simp only [Finset.mem_filter]
  constructor
  · intro h
    obtain ⟨x, hx⟩ := hs
    exact ⟨(h x hx).1, fun y hy => (h y hy).2⟩
  · exact fun h x hx => ⟨h.1, h.2 x hx⟩

open Classical in
private lemma card_filter_hom_exists_eq {V W : Type*} {H : SimpleGraph V} {G : SimpleGraph W}
    (U : Finset (H →g G)) (s : Finset V) (v : W) :
    ((U.filter (fun f => ∃ x ∈ s, f x = v)).card : ℤ) =
      ∑ t ∈ s.powerset.filter (fun t : Finset V => t.Nonempty ∧ H.IsIndepSet (t : Set V)),
        (-1 : ℤ) ^ (t.card + 1) * ((U.filter (fun f => ∀ x ∈ t, f x = v)).card : ℤ) := by
  let A : V → Finset (H →g G) := fun x => U.filter (fun f => f x = v)
  have hunion : U.filter (fun f => ∃ x ∈ s, f x = v) = s.biUnion A := by
    ext f
    simp only [A, Finset.mem_filter, Finset.mem_biUnion]
    constructor
    · rintro ⟨hf, x, hx, rfl⟩
      exact ⟨x, hx, hf, rfl⟩
    · rintro ⟨x, hx, hf, rfl⟩
      exact ⟨hf, x, hx, rfl⟩
  let Q := s.powerset.filter (fun t : Finset V => t.Nonempty)
  have hie : ((s.biUnion A).card : ℤ) = ∑ t ∈ Q, (-1 : ℤ) ^ (t.card + 1) *
      ((U.filter (fun f => ∀ x ∈ t, f x = v)).card : ℤ) := by
    rw [Finset.inclusion_exclusion_card_biUnion s A, Finset.sum_subtype Q (fun _ => Iff.rfl)]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [inf'_filter_hom_apply_eq U t.1 (Finset.mem_filter.mp t.property).2 v]
  rw [hunion, hie]
  simp only [Q, ← Finset.filter_filter]
  symm
  apply Finset.sum_filter_of_ne
  intro t _ hterm
  obtain ⟨f, hf⟩ : (U.filter (fun f => ∀ x ∈ t, f x = v)).Nonempty := by
    by_contra hempty
    exact hterm (by simp [Finset.not_nonempty_iff_eq_empty.mp hempty])
  exact isIndepSet_of_hom_eqOn f (Finset.mem_filter.mp hf).2

private noncomputable def homContractOutsideEquiv {V W : Type*} {H : SimpleGraph V}
    {G : SimpleGraph W} (s : Finset V) (hs : H.IsIndepSet (s : Set V)) (v : W) :
    {f : H →g G // ∀ x ∈ s, f x = v} ≃
      {f : H.contractOutside (s : Set V)ᶜ →g G // f none = v} := by
  classical
  let D := (s : Set V)ᶜ
  have collapse_mem {x : V} (hx : x ∈ s) : collapseOutside D x = none :=
    collapseOutside_of_notMem D (fun h => h hx)
  have collapse_notMem {x : V} (hx : x ∉ s) : collapseOutside D x = some ⟨x, hx⟩ :=
    collapseOutside_of_mem D hx
  let extend (f : {f : H →g G // ∀ x ∈ s, f x = v}) (a : Option D) : W :=
    a.elim v (fun x => f.1 x)
  have extend_collapse (f : {f : H →g G // ∀ x ∈ s, f x = v}) (x : V) :
      extend f (collapseOutside D x) = f.1 x := by
    by_cases hx : x ∈ s
    · rw [collapse_mem hx]
      exact (f.2 x hx).symm
    · rw [collapse_notMem hx]
      rfl
  have collapse_adj {x y : V} (hxy : H.Adj x y) :
      (H.contractOutside D).Adj (collapseOutside D x) (collapseOutside D y) := by
    apply map_adj_apply' hxy
    by_cases hx : x ∈ s
    · rw [collapse_mem hx]
      intro h
      have hy : y ∈ s := not_not.mp ((collapseOutside_eq_none_iff D y).mp h.symm)
      exact hs hx hy hxy.ne hxy
    · rw [collapse_notMem hx]
      exact fun h => hxy.ne ((collapseOutside_eq_some_iff D y _).mp h.symm).symm
  exact
    { toFun := fun f => ⟨⟨extend f, by
        intro a b hab
        rw [contractOutside, map_adj'] at hab
        obtain ⟨-, x, y, hxy, rfl, rfl⟩ := hab
        rw [extend_collapse, extend_collapse]
        exact f.1.map_adj hxy⟩, rfl⟩
      invFun := fun f => ⟨⟨fun x => f.1 (collapseOutside D x),
          fun hxy => f.1.map_adj (collapse_adj hxy)⟩, fun x hx => by
        change f.1 (collapseOutside D x) = v
        rw [collapse_mem hx, f.2]⟩
      left_inv := fun f => Subtype.ext (RelHom.ext (extend_collapse f))
      right_inv := fun f => Subtype.ext (RelHom.ext fun a => by
        cases a with
        | none => exact f.2.symm
        | some x =>
          change f.1 (collapseOutside D x) = f.1 (some x)
          rw [collapse_notMem x.property]) }

/-- For finite simple graphs `H` and `G`, the number of homomorphisms sending some vertex
of `s` to `v` is the alternating sum over nonempty independent subsets `t` of `s`. Each term
counts homomorphisms from the graph obtained by contracting `t` that send its new vertex `none`
to `v`. In particular, `s` may be an orbit of the automorphism group of `H`. -/
public theorem natCard_hom_exists_eq_sum_contractOutside {V W : Type*} [Finite V] [Finite W]
    [DecidableEq V] (H : SimpleGraph V) [DecidableRel H.Adj]
    (G : SimpleGraph W) (s : Finset V) (v : W) :
    (Nat.card {f : H →g G // ∃ x ∈ s, f x = v} : ℤ) =
      ∑ t ∈ s.powerset.filter (fun t : Finset V => t.Nonempty ∧ H.IsIndepSet (t : Set V)),
        (-1 : ℤ) ^ (t.card + 1) *
          (Nat.card {f : H.contractOutside (t : Set V)ᶜ →g G // f none = v} : ℤ) := by
  classical
  let := Fintype.ofFinite (H →g G)
  have hcard (p : (H →g G) → Prop) [DecidablePred p] :
      Nat.card {f : H →g G // p f} = (Finset.univ.filter p).card := by
    rw [Nat.card_eq_fintype_card, Fintype.card_subtype]
  rw [hcard, card_filter_hom_exists_eq Finset.univ s v, Finset.filter_congr_decidable]
  refine Finset.sum_congr rfl fun t ht => ?_
  rw [← Nat.card_congr (homContractOutsideEquiv t (Finset.mem_filter.mp ht).2.2 v), hcard]

end SimpleGraph
