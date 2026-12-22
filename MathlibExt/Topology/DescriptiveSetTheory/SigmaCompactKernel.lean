/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Topology.MetricSpace.Polish
public import Mathlib.Topology.Compactness.SigmaCompact
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.GDelta.MetrizableSpace
import Mathlib.Tactic

/-! # The kernel left after removing open σ-compact sets -/

public noncomputable section

open Set Topology TopologicalSpace

namespace PolishKernel

/-- **The kernel of local σ-compactness.**

The kernel consists of the points for which no open set containing the point is a
countable union of compact sets. The compact sets here are subsets of the given space.

Source: Kernel definition used here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical dichotomy, not this marked definition. -/
@[expose]
def kernel (X : Type*) [TopologicalSpace X] : Set X :=
  {x | ∀ U : Set X, IsOpen U → x ∈ U → ¬ IsSigmaCompact U}

/-- **The largest open σ-compact set.**

In a second-countable space the complement of the kernel is open and σ-compact, and
contains every open σ-compact set. In particular the kernel is closed.

Source: Derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical dichotomy. -/
theorem exterior (X : Type*) [TopologicalSpace X] [SecondCountableTopology X] :
    IsClosed (kernel X) ∧ IsSigmaCompact (kernel X)ᶜ ∧
      ∀ U : Set X, IsOpen U → IsSigmaCompact U → U ⊆ (kernel X)ᶜ := by
  let S := {U : Set X // IsOpen U ∧ IsSigmaCompact U}
  have eq : (kernel X)ᶜ = ⋃ U : S, U.val := by
    ext x; simp only [kernel, mem_compl_iff, mem_ofPred_eq, not_forall, not_not, mem_iUnion, S]
    constructor
    · rintro ⟨U, ou, xu, co⟩; exact ⟨⟨U, ou, co⟩, xu⟩
    · rintro ⟨⟨U, ou, co⟩, xu⟩; exact ⟨U, ou, xu, co⟩
  obtain ⟨s, count, sub⟩ := eq_open_union_countable (fun U : S ↦ U.val) (fun U ↦ U.prop.1)
  refine ⟨isOpen_compl_iff.mp (eq ▸ isOpen_iUnion (fun U : S ↦ U.prop.1)), ?_, ?_⟩
  · rw [eq, ← sub]; exact isSigmaCompact_biUnion count fun U _ ↦ U.prop.2
  · intro U ou co x hx k; exact k U ou hx co

variable {X : Type*} [TopologicalSpace X]

private lemma open_inter [PseudoMetrizableSpace X] {S V : Set X} (co : IsSigmaCompact S)
    (o : IsOpen V) : IsSigmaCompact (S ∩ V) := by
  obtain ⟨K, kc, eq⟩ := co
  obtain ⟨U, uo, e⟩ := o.isClosed_compl.isGδ.eq_iInter_nat
  have v : V = ⋃ n, (U n)ᶜ := by rw [← compl_iInter, ← e, compl_compl]
  rw [← eq, v, iUnion_inter]; apply isSigmaCompact_iUnion; intro n
  rw [inter_iUnion]; exact isSigmaCompact_iUnion_of_isCompact _ fun m ↦
    (kc n).inter_right (uo m).isClosed_compl

private lemma sigma_union {A B : Set X} (a : IsSigmaCompact A) (b : IsSigmaCompact B) :
    IsSigmaCompact (A ∪ B) := by
  rw [union_eq_iUnion]; exact isSigmaCompact_iUnion _ fun i ↦ by cases i <;> assumption

private lemma nowhere_open [SecondCountableTopology X] [PseudoMetrizableSpace X]
    {U : Set (kernel X)} (o : IsOpen U) (ne : U.Nonempty) : ¬ IsSigmaCompact U := by
  rintro co; obtain ⟨x, hx⟩ := ne; obtain ⟨V, vo, eq⟩ := isOpen_induced_iff.mp o
  have cv : IsSigmaCompact ((kernel X) ∩ V) := by
    have img := co.image continuous_subtype_val; rwa [← eq, Subtype.image_preimage_coe] at img
  have rest := open_inter (exterior X).2.1 vo
  apply x.prop V vo (show x ∈ Subtype.val ⁻¹' V from eq ▸ hx)
  have e : (kernel X) ∩ V ∪ (kernel X)ᶜ ∩ V = V := by
    rw [← union_inter_distrib_right, union_compl_self, univ_inter]
  exact e ▸ sigma_union cv rest

/-- **The kernel has no nonempty relatively open σ-compact part.**

In a second-countable pseudometrizable space, even after passing to the closed kernel itself,
every nonempty relatively open set there fails to be σ-compact, and every compact
subset has empty relative interior.

Source: Relative kernel statement derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical dichotomy. -/
theorem nowhere (X : Type*) [TopologicalSpace X] [SecondCountableTopology X]
    [PseudoMetrizableSpace X] :
    (∀ U : Set (kernel X), IsOpen U → U.Nonempty → ¬ IsSigmaCompact U) ∧
    ∀ C : Set (kernel X), IsCompact C → interior C = ∅ := by
  refine ⟨fun _ ↦ nowhere_open, fun C hc ↦ not_nonempty_iff_eq_empty.mp (fun h ↦ ?_)⟩
  apply nowhere_open isOpen_interior h
  simpa [inter_eq_right.mpr interior_subset] using
    open_inter hc.isSigmaCompact (isOpen_interior (s := C))

/-- **The kernel localizes to open subspaces.**

For an open subspace of a pseudometrizable space, a point belongs to its intrinsic kernel
exactly when it belongs to the kernel of the ambient space. The subspace need not be
closed or itself complete.

Source: Open localization derived here. P. Lücke, L. Motto Ros and P. Schlicht,
[*The Hurewicz dichotomy for generalized Baire spaces*](https://arxiv.org/abs/1506.03364v2),
abstract only, for the classical dichotomy. -/
theorem restrict_open [PseudoMetrizableSpace X] {V : Set X} (o : IsOpen V) :
    kernel V = Subtype.val ⁻¹' kernel X := by
  ext x; constructor
  · intro k U ou hx co
    apply k (Subtype.val ⁻¹' U) (ou.preimage continuous_subtype_val) hx
    apply Subtype.isSigmaCompact_iff.mpr
    rw [Subtype.image_preimage_coe, inter_comm]; exact open_inter co o
  · intro k U ou hx co
    exact k (Subtype.val '' U) (o.isOpenEmbedding_subtypeVal.isOpenMap U ou) (mem_image_of_mem _ hx)
      (co.image continuous_subtype_val)

end PolishKernel
