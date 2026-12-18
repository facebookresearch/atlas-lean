/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.CommutingDoubleKernel
public import MathlibExt.Algebra.Homology.CommutingDoubleCokernel

/-!
# Original coefficient squares on actual double kernels and cokernels

Two original operator squares for a coefficient `u` earn both universal
maps. They preserve the original total inclusion/projection and respect
coefficient identity and composition. No map of double objects is supplied
as an input, and the coefficient need not be monic or invertible.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.CommutingOperators

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] {X Y Z : C}

/-- Original operator intertwining equations compose in their actual order. -/
theorem operatorSquare_comp (b : X ⟶ X) (b' : Y ⟶ Y) (b'' : Z ⟶ Z)
    (u : X ⟶ Y) (v : Y ⟶ Z) (hu : b ≫ u = u ≫ b') (hv : b' ≫ v = v ≫ b'') :
    b ≫ (u ≫ v) = (u ≫ v) ≫ b'' := by
  calc
    b ≫ (u ≫ v) = (b ≫ u) ≫ v := (Category.assoc _ _ _).symm
    _ = (u ≫ b') ≫ v := by rw [hu]
    _ = u ≫ (b' ≫ v) := Category.assoc _ _ _
    _ = u ≫ (v ≫ b'') := by rw [hv]
    _ = (u ≫ v) ≫ b'' := (Category.assoc _ _ _).symm

/-- Actual coefficient squares earn the map between original double kernels. -/
def doubleKernelMap (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernel b c h ⟶ doubleKernel b' c' h' :=
  doubleKernelLift b' c' h' (doubleKernelι b c h ≫ u)
    (by rw [Category.assoc, ← hb, ← Category.assoc, doubleKernelι_comp_first, zero_comp])
    (by rw [Category.assoc, ← hc, ← Category.assoc, doubleKernelι_comp_second, zero_comp])

/-- The earned kernel map retains the original coefficient after total inclusion. -/
@[reassoc (attr := simp)]
theorem doubleKernelMap_ι (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleKernelMap b c h b' c' h' u hb hc ≫ doubleKernelι b' c' h' =
      doubleKernelι b c h ≫ u :=
  doubleKernelLift_ι _ _ _ _ _ _

/-- Actual coefficient squares earn the map between original double cokernels. -/
def doubleCokernelMap (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernel b c h ⟶ doubleCokernel b' c' h' :=
  doubleCokernelDesc b c h (u ≫ doubleCokernelπ b' c' h')
    (by rw [← Category.assoc, hb, Category.assoc, first_comp_doubleCokernelπ, comp_zero])
    (by rw [← Category.assoc, hc, Category.assoc, second_comp_doubleCokernelπ, comp_zero])

/-- The earned cokernel map retains the original coefficient before total projection. -/
@[reassoc (attr := simp)]
theorem doubleCokernelπ_map (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (u : X ⟶ Y) (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c') :
    doubleCokernelπ b c h ≫ doubleCokernelMap b c h b' c' h' u hb hc =
      u ≫ doubleCokernelπ b' c' h' :=
  doubleCokernelπ_desc _ _ _ _ _ _

/-- The original identity coefficient gives the identity double-kernel map. -/
theorem doubleKernelMap_id (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleKernelMap b c h b c h (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  apply doubleKernel_hom_ext b c h
  simp only [doubleKernelMap_ι, Category.comp_id, Category.id_comp]

/-- The original identity coefficient gives the identity double-cokernel map. -/
theorem doubleCokernelMap_id (b c : X ⟶ X) (h : b ≫ c = c ≫ b) :
    doubleCokernelMap b c h b c h (𝟙 X) (by simp) (by simp) = 𝟙 _ := by
  apply doubleCokernel_hom_ext b c h
  simp only [doubleCokernelπ_map, Category.comp_id, Category.id_comp]

/-- The earned double-kernel maps respect both original composed coefficient squares. -/
theorem doubleKernelMap_comp
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (b'' c'' : Z ⟶ Z) (h'' : b'' ≫ c'' = c'' ≫ b'')
    (u : X ⟶ Y) (v : Y ⟶ Z)
    (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c')
    (hb' : b' ≫ v = v ≫ b'') (hc' : c' ≫ v = v ≫ c'') :
    doubleKernelMap b c h b'' c'' h'' (u ≫ v)
        (operatorSquare_comp b b' b'' u v hb hb')
        (operatorSquare_comp c c' c'' u v hc hc') =
      doubleKernelMap b c h b' c' h' u hb hc ≫
        doubleKernelMap b' c' h' b'' c'' h'' v hb' hc' := by
  apply doubleKernel_hom_ext b'' c'' h''
  simp only [Category.assoc, doubleKernelMap_ι, doubleKernelMap_ι_assoc]

/-- The earned double-cokernel maps respect the same original coefficient composition. -/
theorem doubleCokernelMap_comp
    (b c : X ⟶ X) (h : b ≫ c = c ≫ b)
    (b' c' : Y ⟶ Y) (h' : b' ≫ c' = c' ≫ b')
    (b'' c'' : Z ⟶ Z) (h'' : b'' ≫ c'' = c'' ≫ b'')
    (u : X ⟶ Y) (v : Y ⟶ Z)
    (hb : b ≫ u = u ≫ b') (hc : c ≫ u = u ≫ c')
    (hb' : b' ≫ v = v ≫ b'') (hc' : c' ≫ v = v ≫ c'') :
    doubleCokernelMap b c h b'' c'' h'' (u ≫ v)
        (operatorSquare_comp b b' b'' u v hb hb')
        (operatorSquare_comp c c' c'' u v hc hc') =
      doubleCokernelMap b c h b' c' h' u hb hc ≫
        doubleCokernelMap b' c' h' b'' c'' h'' v hb' hc' := by
  apply doubleCokernel_hom_ext b c h
  simp only [Category.assoc, doubleCokernelπ_map, doubleCokernelπ_map_assoc]

end CategoryTheory.Limits.CommutingOperators
