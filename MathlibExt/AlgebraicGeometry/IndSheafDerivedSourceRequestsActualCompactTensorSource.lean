/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.IndSheafCoefficientModels
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Compact support of the sheafified coefficient tensor

For a field `k` and a topological space `X` admitting sheafification of presheaves of
`k`-modules, the sheafified pointwise tensor of two compactly supported sheaves of
`k`-modules on `X` is compactly supported. Its support is a closed subset of the
support of the first factor; no separation axiom on `X` is needed.

## References

* Masaki Kashiwara and Pierre Schapira, *Ind-sheaves*, Astérisque 271 (2001), vi+136 pp.,
  Definition 2.4.1(ii), p. 23 (the ordinary sheaf tensor), and Definition 4.2.1, p. 55
  (the tensor on ind-sheaves using the ordinary tensor on generators).
  https://www.numdam.org/item/AST_2001__271__R1_0/
* Andrea D’Agnolo and Masaki Kashiwara, *Riemann-Hilbert correspondence for holonomic
  D-modules*, Publications Mathématiques de l’IHÉS 123 (2016), 69–197, §2.2, p. 76
  (compactly supported sheaves as ind-sheaf generators).
  https://doi.org/10.1007/s10240-015-0076-y
-/

namespace MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource

open CategoryTheory CategoryTheory.Limits MonoidalCategory Opposite TopologicalSpace
open CompactSupportIndSheaves IndSheafCoefficientModels

open TopCat.Presheaf
open scoped TensorProduct

-- Every pure tensor has zero germ when its first factor has zero germ.
private theorem isZero_stalk_tensor_of_left {k : Type} [Field k] {X : TopCat.{0}}
    (F G : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) (x : X) (hF : IsZero (stalk F x)) :
    IsZero (stalk (F ⊗ G : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) x) := by
  let P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k := F ⊗ G
  change IsZero (stalk P x)
  apply (IsZero.iff_id_eq_zero _).2
  apply stalk_hom_ext P
  intro U hxU
  rw [Category.comp_id, comp_zero]
  apply ModuleCat.hom_ext
  apply TensorProduct.ext'
  intro a b
  have := ModuleCat.subsingleton_of_isZero hF
  obtain ⟨V, hxV, i, _, h⟩ := germ_eq F x hxU hxU a 0 (Subsingleton.elim _ _)
  rw [map_zero] at h
  have hi : P.map i.op (a ⊗ₜ b) = 0 := calc
    _ = F.map i.op a ⊗ₜ[k] G.map i.op b :=
      ModuleCat.MonoidalCategory.tensorHom_tmul (F.map i.op) (G.map i.op) a b
    _ = 0 := by rw [h, TensorProduct.zero_tmul]
  change germ P U x hxU (a ⊗ₜ b) = 0
  calc
    _ = germ P V x hxV (P.map i.op (a ⊗ₜ b)) := (germ_res_apply P i x hxV _).symm
    _ = 0 := by rw [hi, map_zero]

/-- The sheafification of the actual coefficient tensor preserves compact support on generators. -/
public theorem actual_compact_tensor_source (k : Type) [Field k] (X : TopCat.{0})
    [HasSheafify (Opens.grothendieckTopology X) (ModuleCat.{0} k)] : CompactTensorSource k X := by
  refine ⟨fun F G ↦ ?_⟩
  change IsCompact (ordinarySupport k X ((ordinaryTensor k X).obj (F.obj, G.obj)))
  have hF : IsCompact (ordinarySupport k X F.obj) := F.property
  refine hF.of_isClosed_subset isClosed_closure (closure_minimal ?_ isClosed_closure)
  intro x hx
  by_contra hxF
  have hFzero : IsZero (F.obj.presheaf.stalk x) := by
    by_contra h
    exact hxF (subset_closure h)
  let P : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k :=
    (F.obj.presheaf : (Opens X)ᵒᵖ ⥤ ModuleCat.{0} k) ⊗ G.obj.presheaf
  have hP : IsZero (stalk P x) := isZero_stalk_tensor_of_left _ _ _ hFzero
  let f := (TopCat.Presheaf.stalkFunctor (ModuleCat.{0} k) x).map
    (toSheafify (Opens.grothendieckTopology X) P)
  have : IsIso f := TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x (ModuleCat.{0} k) P
  exact hx (hP.of_iso (asIso f).symm)

end MathlibExt.AlgebraicGeometry.IndSheafDerivedSourceRequestsActualCompactTensorSource
