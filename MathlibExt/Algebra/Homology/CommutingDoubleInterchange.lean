/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleOperatorMaps

/-!
# Earned order interchange for two commuting original operators

Each total inclusion is killed by both original operators, and each total
projection kills both. These actual universal properties construct the
two order-interchange isomorphisms and their original coefficient squares.
No supplied model or interchange isomorphism is an input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] {X Y : C}

/-- The original inclusion lifts through the double kernel in reversed order. -/
def doubleKernelSwap (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernel b c h ⟶ doubleKernel c b h.symm :=
  doubleKernelLift c b h.symm (doubleKernelι b c h)
    (doubleKernelι_comp_second b c h) (doubleKernelι_comp_first b c h)

/-- Order interchange retains the original total kernel inclusion. -/
@[reassoc (attr := simp)]
theorem doubleKernelSwap_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelSwap b c h ≫ doubleKernelι c b h.symm = doubleKernelι b c h :=
  doubleKernelLift_ι _ _ _ _ _ _

/-- The original total kernel inclusions prove both interchange inverse laws. -/
def doubleKernelSwapIso (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernel b c h ≅ doubleKernel c b h.symm where
  hom := doubleKernelSwap b c h
  inv := doubleKernelSwap c b h.symm
  hom_inv_id := by
    apply doubleKernel_hom_ext b c h
    simp only [Category.assoc, doubleKernelSwap_ι, Category.id_comp]
  inv_hom_id := by
    apply doubleKernel_hom_ext c b h.symm
    simp only [Category.assoc, doubleKernelSwap_ι, Category.id_comp]

/-- The original projection descends through the double cokernel in reversed order. -/
def doubleCokernelSwap (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernel b c h ⟶ doubleCokernel c b h.symm :=
  doubleCokernelDesc b c h (doubleCokernelπ c b h.symm)
    (second_comp_doubleCokernelπ c b h.symm) (first_comp_doubleCokernelπ c b h.symm)

/-- Order interchange retains the original total cokernel projection. -/
@[reassoc (attr := simp)]
theorem doubleCokernelπ_swap (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelπ b c h ≫ doubleCokernelSwap b c h = doubleCokernelπ c b h.symm :=
  doubleCokernelπ_desc _ _ _ _ _ _

/-- The original total cokernel projections prove both interchange inverse laws. -/
def doubleCokernelSwapIso (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernel b c h ≅ doubleCokernel c b h.symm where
  hom := doubleCokernelSwap b c h
  inv := doubleCokernelSwap c b h.symm
  hom_inv_id := by
    apply doubleCokernel_hom_ext b c h
    simp only [← Category.assoc, doubleCokernelπ_swap, Category.comp_id]
  inv_hom_id := by
    apply doubleCokernel_hom_ext c b h.symm
    simp only [← Category.assoc, doubleCokernelπ_swap, Category.comp_id]

/-- Original coefficient maps commute with the actual double-kernel interchange. -/
theorem doubleKernelSwap_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernelMap b c h b' c' h' u hb hc ≫ (doubleKernelSwapIso b' c' h').hom =
      (doubleKernelSwapIso b c h).hom ≫
        doubleKernelMap c b h.symm c' b' h'.symm u hc hb := by
  apply doubleKernel_hom_ext c' b' h'.symm
  simp only [doubleKernelSwapIso, Category.assoc, doubleKernelSwap_ι,
    doubleKernelSwap_ι_assoc, doubleKernelMap_ι]

/-- Original coefficient maps commute with the actual double-cokernel interchange. -/
theorem doubleCokernelSwap_naturality
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelMap b c h b' c' h' u hb hc ≫ (doubleCokernelSwapIso b' c' h').hom =
      (doubleCokernelSwapIso b c h).hom ≫
        doubleCokernelMap c b h.symm c' b' h'.symm u hc hb := by
  apply doubleCokernel_hom_ext b c h
  simp only [doubleCokernelSwapIso, Category.assoc, doubleCokernelπ_swap,
    doubleCokernelπ_swap_assoc, doubleCokernelπ_map, doubleCokernelπ_map_assoc]

end CategoryTheory.Limits.CommutingOperators
