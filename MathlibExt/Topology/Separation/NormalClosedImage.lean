/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Topology.ShrinkingLemma

/-!
# The fourth separation axiom: closed images and finite closed families

Two facts about the fourth separation axiom (`NormalSpace`: disjoint closed sets have disjoint
open neighbourhoods), from Section 15 of O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and
V. M. Kharlamov, *Elementary Topology Problem Textbook*.

* A finite family of closed sets with empty intersection has open neighbourhoods with empty
  intersection; for three sets this is Problem 15.24 of the book.
* The image of a space satisfying the fourth separation axiom under a continuous closed surjection
  satisfies it too, and so does a normal (`T4Space`) image: Problem 15.26 of the book.

## Main results

* `NormalSpace.exists_isOpen_superset_iInter_eq_empty`: finite families.
* `NormalSpace.exists_isOpen_superset_inter_inter_eq_empty`: three closed sets.
* `IsClosedMap.normalSpace`, `IsClosedMap.t4Space`: closed continuous images.
-/

@[expose] public section

open Set Function

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

/-- **Open neighbourhoods with empty intersection for a finite family of closed sets.** Let $X$
be a topological space satisfying the fourth separation axiom (any two disjoint closed sets have
disjoint open neighbourhoods), and let $(F_i)_{i \in \iota}$ be a finite family of closed subsets
of $X$ with $\bigcap_i F_i = \varnothing$. Then there are open sets $U_i \supseteq F_i$ with
$\bigcap_i U_i = \varnothing$.

O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology Problem
Textbook*, Problem 15.24, p. 85, states this for three closed sets; the case of an arbitrary
finite family is derived here. -/
theorem NormalSpace.exists_isOpen_superset_iInter_eq_empty [NormalSpace X] {ι : Type*} [Finite ι]
    {F : ι → Set X} (hF : ∀ i, IsClosed (F i)) (hFi : ⋂ i, F i = ∅) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, F i ⊆ U i) ∧ ⋂ i, U i = ∅ := by
  have hcover : ⋃ i, (F i)ᶜ = univ := by
    rw [← compl_iInter, hFi, compl_empty]
  obtain ⟨v, hvU, hvo, hvF⟩ := exists_iUnion_eq_closure_subset (fun i => (hF i).isOpen_compl)
    (fun _ => toFinite _) hcover
  refine ⟨fun i => (closure (v i))ᶜ, fun i => isClosed_closure.isOpen_compl, fun i x hx hxv => ?_,
    ?_⟩
  · exact hvF i hxv hx
  · rw [← compl_iUnion, compl_empty_iff, eq_univ_iff_forall]
    intro x
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hvU.symm ▸ mem_univ x : x ∈ ⋃ i, v i)
    exact mem_iUnion.2 ⟨i, subset_closure hi⟩

/-- **Open neighbourhoods with empty intersection for three closed sets.** Let $X$ be a
topological space satisfying the fourth separation axiom (any two disjoint closed sets have
disjoint open neighbourhoods), and let $F_1, F_2, F_3$ be closed subsets of $X$ with
$F_1 \cap F_2 \cap F_3 = \varnothing$. Then there are open sets $U_1 \supseteq F_1$,
$U_2 \supseteq F_2$ and $U_3 \supseteq F_3$ with $U_1 \cap U_2 \cap U_3 = \varnothing$.

O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology Problem
Textbook*, Problem 15.24, p. 85. -/
theorem NormalSpace.exists_isOpen_superset_inter_inter_eq_empty [NormalSpace X]
    {F₁ F₂ F₃ : Set X} (h₁ : IsClosed F₁) (h₂ : IsClosed F₂) (h₃ : IsClosed F₃)
    (h : F₁ ∩ F₂ ∩ F₃ = ∅) :
    ∃ U₁ U₂ U₃ : Set X, IsOpen U₁ ∧ IsOpen U₂ ∧ IsOpen U₃ ∧ F₁ ⊆ U₁ ∧ F₂ ⊆ U₂ ∧ F₃ ⊆ U₃ ∧
      U₁ ∩ U₂ ∩ U₃ = ∅ := by
  let F : Fin 3 → Set X := ![F₁, F₂, F₃]
  have hF : ∀ i, IsClosed (F i) := by
    simp [F, Fin.forall_fin_succ, h₁, h₂, h₃]
  have hFi : ⋂ i, F i = ∅ := by
    rw [← h]; ext x; simp [F, Fin.forall_fin_succ, and_assoc]
  obtain ⟨U, hUo, hFU, hU⟩ := NormalSpace.exists_isOpen_superset_iInter_eq_empty hF hFi
  refine ⟨U 0, U 1, U 2, hUo 0, hUo 1, hUo 2, hFU 0, hFU 1, hFU 2, ?_⟩
  rw [← hU]; ext x; simp [Fin.forall_fin_succ, and_assoc]

/-- **Closed continuous images preserve the fourth separation axiom.** Let $f \colon X \to Y$ be a
continuous surjection that maps closed sets to closed sets. If $X$ satisfies the fourth separation
axiom (any two disjoint closed sets have disjoint open neighbourhoods), then so does $Y$.

O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology Problem
Textbook*, Problem 15.26, p. 85, states this for normal spaces (those satisfying the first and
fourth separation axioms); the statement for the fourth axiom alone is derived here. -/
theorem IsClosedMap.normalSpace [NormalSpace X] {f : X → Y} (hf : IsClosedMap f)
    (hcont : Continuous f) (hsurj : Surjective f) : NormalSpace Y where
  normal s t hs ht hst := by
    obtain ⟨U, V, hU, hV, hsU, htV, hUV⟩ :=
      NormalSpace.normal _ _ (hs.preimage hcont) (ht.preimage hcont) (hst.preimage f)
    refine ⟨(f '' Uᶜ)ᶜ, (f '' Vᶜ)ᶜ, (hf _ hU.isClosed_compl).isOpen_compl,
      (hf _ hV.isClosed_compl).isOpen_compl, ?_, ?_, ?_⟩
    · rintro y hy ⟨x, hx, rfl⟩
      exact hx (hsU hy)
    · rintro y hy ⟨x, hx, rfl⟩
      exact hx (htV hy)
    · rw [Set.disjoint_left]
      intro y hyU hyV
      obtain ⟨x, rfl⟩ := hsurj y
      have hxU : x ∈ U := by
        by_contra hx; exact hyU ⟨x, hx, rfl⟩
      have hxV : x ∈ V := by
        by_contra hx; exact hyV ⟨x, hx, rfl⟩
      exact Set.disjoint_left.1 hUV hxU hxV

/-- **Closed continuous images of normal spaces are normal.** Let $f \colon X \to Y$ be a
continuous surjection that maps closed sets to closed sets. If $X$ is normal, that is, satisfies
the first separation axiom (points are closed) and the fourth (any two disjoint closed sets have
disjoint open neighbourhoods), then so is $Y$.

O. Ya. Viro, O. A. Ivanov, N. Yu. Netsvetaev and V. M. Kharlamov, *Elementary Topology Problem
Textbook*, Problem 15.26, p. 85. -/
theorem IsClosedMap.t4Space [T4Space X] {f : X → Y} (hf : IsClosedMap f) (hcont : Continuous f)
    (hsurj : Surjective f) : T4Space Y :=
  haveI : NormalSpace Y := hf.normalSpace hcont hsurj
  haveI : T1Space Y := ⟨fun y => by
    obtain ⟨x, rfl⟩ := hsurj y
    simpa using hf _ (isClosed_singleton (x := x))⟩
  inferInstance
