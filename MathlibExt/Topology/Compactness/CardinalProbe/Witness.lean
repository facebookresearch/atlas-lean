/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Topology.Compactness.CardinalProbe.Tails
import Mathlib.Tactic

/-!
# The closed relation of missed finite subfamilies
-/

public noncomputable section
open Set Function Filter Topology TopologicalSpace Cardinal
open scoped Cardinal
namespace Topology.CardinalProbe

universe u v w

variable {I : Type u} {X : Type*} [TopologicalSpace X]
attribute [local instance] tailTopology

lemma open_tail (F : Finset I) : IsOpen (tail F) := by
  apply isOpen_iff_mem_nhds.mpr; rintro (_|t) ht
  · exact tail_at F
  · rw [at_tag]; exact ht

@[expose]
def missed (U : I → Set X) : Set (X × Option (Finset I)) := (⋃ i, U i ×ˢ tail {i})ᶜ

lemma missed_closed (U : I → Set X) (h : ∀ i, IsOpen (U i)) : IsClosed (missed U) :=
  (isOpen_iUnion fun i => (h i).prod (open_tail {i})).isClosed_compl

omit [TopologicalSpace X] in
lemma missed_tag (U : I → Set X) (x : X) (F : Finset I) :
    (x, some F) ∈ missed U ↔ x ∉ ⋃ i ∈ F, U i := by
  classical
  simp [missed, tail, not_exists, and_comm]

omit [TopologicalSpace X] in
lemma missed_tip (U : I → Set X) (x : X) : (x, none) ∈ missed U ↔ x ∉ ⋃ i, U i := by
  simp [missed, tail]

/-- **A failed finite-subcover test has a marked closed witness in the product.**
Suppose an open family indexed by $I$ covers the fiber over $y$ and no finite subfamily does.
There is a closed relation in the source times the finite-subset probe whose image contains
$(y, F)$ at every finite tag and omits $(y, \infty)$, although the latter lies in its closure.


Source: O. Viro, O. Ivanov, N. Netsvetaev and V. Kharlamov,
[*Elementary Topology*](https://www.math.stonybrook.edu/~oleg/easymath/topoman/eng-book-nopfs.pdf),
§20, 20.18–20.19, printed p. 109, for context on closed projections with a compact factor.
The cardinal test here is derived. -/
theorem bad_image {Y : Type*} [TopologicalSpace Y] (f : X → Y) (y : Y) (U : I → Set X)
    (op : ∀ i, IsOpen (U i)) (cov : f ⁻¹' {y} ⊆ ⋃ i, U i) (bad : ¬ FiniteSelection (f ⁻¹' {y}) U) :
    let S := (Prod.map f (id : Option (Finset I) → _)) '' missed U
    IsClosed (missed U) ∧ (∀ F, (y, some F) ∈ S) ∧ (y, none) ∉ S ∧ (y, none) ∈ closure S := by
  classical
  intro S
  have every (F : Finset I) : (y, some F) ∈ S := by
    have fail : ¬ f ⁻¹' {y} ⊆ ⋃ i ∈ F, U i := fun h => bad ⟨F, h⟩
    obtain ⟨x, hx, miss⟩ := Set.not_subset.mp fail
    exact ⟨(x, some F), (missed_tag ..).mpr miss, Prod.ext hx rfl⟩
  refine ⟨missed_closed U op, every, ?_, ?_⟩
  · rintro ⟨⟨x, t⟩, mem, e⟩; obtain ⟨h₁, h₂⟩ := Prod.ext_iff.mp e
    change t = none at h₂; subst t; exact (missed_tip ..).mp mem (cov h₁)
  · exact isClosed_closure.mem_of_tendsto (tendsto_const_nhds.prodMk_nhds tag_limit)
      (Eventually.of_forall fun F => subset_closure (every F))

end Topology.CardinalProbe
