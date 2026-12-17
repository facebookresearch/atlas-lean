/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua
module

public import Mathlib.Algebra.Group.Invertible.Basic
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.RegularAugmentationInvariants
public import MathlibExt.RepresentationTheory.Homological.GroupCohomology.FiniteGroupCoefficientExactness

/-!
# **The sharp group-order criterion for degree-zero coefficient epimorphisms**

For a finite group \(G\) over a commutative ring \(k\), the original \(H^0(G,-)\) preserves
epimorphisms exactly when \(|G|\in k^\times\). It is enough to test the canonical epic
augmentation \(k[G]\to k_{\mathrm{triv}}\): an invariant lift of \(1\) has constant
coefficient \(c\), and \(|G|c=1\). The converse uses the actual averaging projection.
The invariants right adjoint then gives the previously earned exact coefficient functor.

Source: derived here.
-/

@[expose] public noncomputable section
set_option autoImplicit false
open CategoryTheory Limits

namespace groupCohomology

universe u
variable {k G : Type u} [CommRing k] [Group G] [Fintype G]

/-- **Epic invariant augmentation forces the actual group order to be a unit.**
If \(\varepsilon^G:k[G]^G\to k_{\mathrm{triv}}^G\) is epic, an original invariant lift
of \(1\) supplies \(c\in k\) with \(|G|c=1\).

Source: derived here. -/
theorem isUnit_card_of_epi_invariant_augmentation
    [Epi ((Rep.invariantsFunctor k G).map (regularAugmentation (k := k) (G := G)))] :
    IsUnit (Fintype.card G : k) := by
  let oneInvariant : (Rep.trivial k G k).ρ.invariants := ⟨1, by intro g; rfl⟩
  obtain ⟨v, hv⟩ := (ModuleCat.epi_iff_surjective
    ((Rep.invariantsFunctor k G).map (regularAugmentation (k := k) (G := G)))).1
      inferInstance oneInvariant
  have he : (regularAugmentation (k := k) (G := G)).hom v = 1 :=
    congrArg Subtype.val hv
  rw [regularAugmentation_invariant] at he
  refine ⟨⟨(Fintype.card G : k), v.val.coeff (1 : G), he, ?_⟩, rfl⟩
  simpa only [mul_comm] using he

/-- **Epic original degree-zero augmentation forces unit group order.**
If \(H^0(G,\varepsilon)\) is epic, its original natural invariant chart gives
an epic \(\varepsilon^G\), so \(|G|\in k^\times\).

Source: derived here. -/
theorem isUnit_card_of_epi_H0_augmentation
    [Epi (map (MonoidHom.id G) (regularAugmentation (k := k) (G := G)) 0)] :
    IsUnit (Fintype.card G : k) := by
  have h := map_id_comp_H0Iso_hom (regularAugmentation (k := k) (G := G))
  haveI : Epi ((H0Iso (Rep.leftRegular k G)).hom ≫
      (Rep.invariantsFunctor k G).map (regularAugmentation (k := k) (G := G))) := by
    rw [← h]
    infer_instance
  haveI : Epi ((Rep.invariantsFunctor k G).map
      (regularAugmentation (k := k) (G := G))) :=
    epi_of_epi (H0Iso (Rep.leftRegular k G)).hom _
  exact isUnit_card_of_epi_invariant_augmentation

/-- **The canonical regular augmentation tests the group-order unit exactly.**
The original coefficient map satisfies
\(H^0(G,\varepsilon)\text{ epic}\iff |G|\in k^\times\).

Source: derived here. -/
theorem epi_H0_augmentation_iff_isUnit_card :
    Epi (map (MonoidHom.id G) (regularAugmentation (k := k) (G := G)) 0) ↔
      IsUnit (Fintype.card G : k) := by
  constructor
  · intro h
    letI := h
    exact isUnit_card_of_epi_H0_augmentation
  · intro h
    letI : Invertible (Fintype.card G : k) := Classical.choice h.nonempty_invertible
    change Epi ((functor k G 0).map (regularAugmentation (k := k) (G := G)))
    infer_instance

/-- **Unit group order exactly characterizes degree-zero preservation of epimorphisms.**
For finite \(G\), the original functor \(H^0(G,-)\) preserves all coefficient epimorphisms
if and only if \(|G|\in k^\times\). Its single regular augmentation is already sufficient.

Source: derived here. -/
theorem H0_preservesEpimorphisms_iff_isUnit_card :
    (functor k G 0).PreservesEpimorphisms ↔ IsUnit (Fintype.card G : k) := by
  constructor
  · intro h
    letI := h
    haveI : Epi (map (MonoidHom.id G) (regularAugmentation (k := k) (G := G)) 0) := by
      change Epi ((functor k G 0).map (regularAugmentation (k := k) (G := G)))
      infer_instance
    exact isUnit_card_of_epi_H0_augmentation
  · intro h
    letI : Invertible (Fintype.card G : k) := Classical.choice h.nonempty_invertible
    infer_instance

/-- **Unit group order exactly characterizes degree-zero preservation of homology.**
For finite \(G\), the original \(H^0(G,-)\) preserves kernels and cokernels if and only
if \(|G|\in k^\times\). The necessary epic augmentation is already an actual coefficient map.

Source: derived here. -/
theorem H0_preservesHomology_iff_isUnit_card :
    (functor k G 0).PreservesHomology ↔ IsUnit (Fintype.card G : k) := by
  constructor
  · intro h
    letI := h
    have hp : (functor k G 0).PreservesEpimorphisms :=
      Functor.preservesEpimorphisms_of_map_exact _ (fun S hS => hS.map _)
    exact H0_preservesEpimorphisms_iff_isUnit_card.1 hp
  · intro h
    letI : Invertible (Fintype.card G : k) := Classical.choice h.nonempty_invertible
    infer_instance

/-- **The whole original coefficient cohomology family is exact exactly for unit group order.**
For finite \(G\), every \(H^n(G,-)\) preserves homology if and only if \(|G|\in k^\times\).
The forward direction needs only degree zero, and the reverse direction uses the actual
averaging construction and original positive-degree zero objects.

Source: derived here. -/
theorem all_groupCohomology_preservesHomology_iff_isUnit_card :
    (∀ n : ℕ, (functor k G n).PreservesHomology) ↔ IsUnit (Fintype.card G : k) := by
  constructor
  · intro h
    exact H0_preservesHomology_iff_isUnit_card.1 (h 0)
  · intro h
    letI : Invertible (Fintype.card G : k) := Classical.choice h.nonempty_invertible
    intro n
    infer_instance

end groupCohomology
