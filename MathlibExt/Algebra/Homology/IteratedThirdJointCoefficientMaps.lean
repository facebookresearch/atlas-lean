/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.IteratedThirdJointKernel
public import MathlibExt.Algebra.Homology.IteratedThirdJointCokernel
public import MathlibExt.Algebra.Homology.HeterogeneousJointCoefficientMaps

/-!
# Four independent original coefficients on third joint equations and images

The three original squares for a common-source coefficient and three
target coefficients earn the actual third-kernel map. Dually, a common
target and three independent image coefficients earn the third-cokernel
map. Identity and composition preserve all four original maps, with no
assumed action on a kernel, quotient or iterated object.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe u v

namespace CategoryTheory.Limits.JointEquations

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
  [HasKernels C] [HasCokernels C] [HasBinaryProducts C] [HasBinaryCoproducts C]
  {X Y Z T X' Y' Z' T' X'' Y'' Z'' T'' : C}

/-- Three original coefficient squares earn the actual common-source third-kernel map. -/
def iteratedThirdKernelMap
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernel b c e ⟶ iteratedThirdKernel b' c' e' :=
  iteratedThirdKernelLift b' c' e' (iteratedThirdKernelι b c e ≫ u)
    (by rw [Category.assoc, ← hb, ← Category.assoc, iteratedThirdKernelι_first, zero_comp])
    (by rw [Category.assoc, ← hc, ← Category.assoc, iteratedThirdKernelι_second, zero_comp])
    (by rw [Category.assoc, ← he, ← Category.assoc, iteratedThirdKernelι_third, zero_comp])

/-- The actual third-kernel coefficient map retains its original common-source equation. -/
@[reassoc (attr := simp)]
theorem iteratedThirdKernelMap_ι
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e') :
    iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdKernelι b' c' e' = iteratedThirdKernelι b c e ≫ u :=
  iteratedThirdKernelLift_ι _ _ _ _ _ _ _

/-- Three original image squares earn the actual common-target third-cokernel map. -/
def iteratedThirdCokernelMap
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernel b c e ⟶ iteratedThirdCokernel b' c' e' :=
  iteratedThirdCokernelDesc b c e (u ≫ iteratedThirdCokernelπ b' c' e')
    (by rw [← Category.assoc, hb, Category.assoc, first_iteratedThirdCokernelπ, comp_zero])
    (by rw [← Category.assoc, hc, Category.assoc, second_iteratedThirdCokernelπ, comp_zero])
    (by rw [← Category.assoc, he, Category.assoc, third_iteratedThirdCokernelπ, comp_zero])

/-- The actual third-cokernel coefficient map retains the original common-target equation. -/
@[reassoc (attr := simp)]
theorem iteratedThirdCokernelπ_map
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e') :
    iteratedThirdCokernelπ b c e ≫ iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he =
      u ≫ iteratedThirdCokernelπ b' c' e' := iteratedThirdCokernelπ_desc _ _ _ _ _ _ _

/-- The original identity coefficient quadruple gives the actual third-kernel identity. -/
theorem iteratedThirdKernelMap_id (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T) :
    iteratedThirdKernelMap b c e b c e (𝟙 X) (𝟙 Y) (𝟙 Z) (𝟙 T)
      (by simp) (by simp) (by simp) = 𝟙 (iteratedThirdKernel b c e) := by
  apply iteratedThirdKernel_hom_ext b c e
  simp only [iteratedThirdKernelMap_ι, Category.comp_id, Category.id_comp]

/-- The original identity quadruple gives the actual third-cokernel identity. -/
theorem iteratedThirdCokernelMap_id (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X) :
    iteratedThirdCokernelMap b c e b c e (𝟙 X) (𝟙 Y) (𝟙 Z) (𝟙 T)
      (by simp) (by simp) (by simp) = 𝟙 (iteratedThirdCokernel b c e) := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [iteratedThirdCokernelπ_map, Category.comp_id, Category.id_comp]

/-- All four original source/target coefficients compose in the actual third-kernel map. -/
theorem iteratedThirdKernelMap_comp
    (b : X ⟶ Y) (c : X ⟶ Z) (e : X ⟶ T)
    (b' : X' ⟶ Y') (c' : X' ⟶ Z') (e' : X' ⟶ T')
    (b'' : X'' ⟶ Y'') (c'' : X'' ⟶ Z'') (e'' : X'' ⟶ T'')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'') (t' : T' ⟶ T'')
    (hb : b ≫ v = u ≫ b') (hc : c ≫ w = u ≫ c') (he : e ≫ t = u ≫ e')
    (hb' : b' ≫ v' = u' ≫ b'') (hc' : c' ≫ w' = u' ≫ c'') (he' : e' ≫ t' = u' ≫ e'') :
    iteratedThirdKernelMap b c e b'' c'' e'' (u ≫ u') (v ≫ v') (w ≫ w') (t ≫ t')
        (by rw [← Category.assoc, hb, Category.assoc, hb', ← Category.assoc])
        (by rw [← Category.assoc, hc, Category.assoc, hc', ← Category.assoc])
        (by rw [← Category.assoc, he, Category.assoc, he', ← Category.assoc]) =
      iteratedThirdKernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdKernelMap b' c' e' b'' c'' e'' u' v' w' t' hb' hc' he' := by
  apply iteratedThirdKernel_hom_ext b'' c'' e''
  simp only [Category.assoc, iteratedThirdKernelMap_ι, iteratedThirdKernelMap_ι_assoc]

/-- The four original image coefficients compose in the dual third-cokernel map. -/
theorem iteratedThirdCokernelMap_comp
    (b : Y ⟶ X) (c : Z ⟶ X) (e : T ⟶ X)
    (b' : Y' ⟶ X') (c' : Z' ⟶ X') (e' : T' ⟶ X')
    (b'' : Y'' ⟶ X'') (c'' : Z'' ⟶ X'') (e'' : T'' ⟶ X'')
    (u : X ⟶ X') (v : Y ⟶ Y') (w : Z ⟶ Z') (t : T ⟶ T')
    (u' : X' ⟶ X'') (v' : Y' ⟶ Y'') (w' : Z' ⟶ Z'') (t' : T' ⟶ T'')
    (hb : b ≫ u = v ≫ b') (hc : c ≫ u = w ≫ c') (he : e ≫ u = t ≫ e')
    (hb' : b' ≫ u' = v' ≫ b'') (hc' : c' ≫ u' = w' ≫ c'') (he' : e' ≫ u' = t' ≫ e'') :
    iteratedThirdCokernelMap b c e b'' c'' e'' (u ≫ u') (v ≫ v') (w ≫ w') (t ≫ t')
        (by rw [← Category.assoc, hb, Category.assoc, hb', ← Category.assoc])
        (by rw [← Category.assoc, hc, Category.assoc, hc', ← Category.assoc])
        (by rw [← Category.assoc, he, Category.assoc, he', ← Category.assoc]) =
      iteratedThirdCokernelMap b c e b' c' e' u v w t hb hc he ≫
        iteratedThirdCokernelMap b' c' e' b'' c'' e'' u' v' w' t' hb' hc' he' := by
  apply iteratedThirdCokernel_hom_ext b c e
  simp only [Category.assoc, iteratedThirdCokernelπ_map, iteratedThirdCokernelπ_map_assoc]

end CategoryTheory.Limits.JointEquations
