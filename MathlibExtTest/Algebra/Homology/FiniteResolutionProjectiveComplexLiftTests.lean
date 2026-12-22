/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

-- Author: @toskua, Avocado
module

public import MathlibExt.Algebra.Homology.FiniteResolutionProjectiveComplexLift

/-!
# Examples for lifting projective complexes to finite resolutions

These examples exercise augmented comparison maps, their homotopy-category images, and the
stated transport or projectivity hypotheses.
-/

@[expose] public section

set_option autoImplicit false

noncomputable section

open CategoryTheory

universe vP uP vA uA

namespace MathlibExtTest.Algebra.Homology.FiniteResolutionProjectiveComplexLiftTests

#check @CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex
#check @CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex_f_zero_comp
#check @CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex_commutes

section Generic

variable {P : Type uP} [Category.{vP} P] [Preadditive P]
variable {A : Type uA} [Category.{vA} A] [Abelian A]
variable {i : P ⥤ A} [i.Additive]
variable {Y Z : A}
variable (K : ChainComplex A ℕ)
variable (ε : K ⟶ (ChainComplex.single₀ A).obj Y)
variable (hK : ∀ n, Projective (K.X n))
variable (Q : CategoryTheory.Abelian.FiniteResolution i Z)
variable (f : Y ⟶ Z)
variable (hproj : ∀ P₀ : P, Projective (i.obj P₀))

example : K ⟶ Q.mappedComplex :=
  Q.liftFromProjectiveComplex K ε hK f hproj

example :
    (Q.liftFromProjectiveComplex K ε hK f hproj).f 0 ≫
        Q.augmentation.f 0 =
      ε.f 0 ≫ f :=
  Q.liftFromProjectiveComplex_f_zero_comp K ε hK f hproj

example :
    (Q.liftFromProjectiveComplex K ε hK f hproj).f 1 ≫
        Q.mappedComplex.d 1 0 =
      K.d 1 0 ≫
        (Q.liftFromProjectiveComplex K ε hK f hproj).f 0 :=
  (Q.liftFromProjectiveComplex K ε hK f hproj).comm 1 0

example :
    Q.liftFromProjectiveComplex K ε hK f hproj ≫ Q.augmentation =
      ε ≫ (ChainComplex.single₀ A).map f :=
  Q.liftFromProjectiveComplex_commutes K ε hK f hproj

-- The generic lift also accepts projectivity supplied by the available instances.
example : K ⟶ Q.mappedComplex := by
  letI (P₀ : P) : Projective (i.obj P₀) := hproj P₀
  exact Q.liftFromProjectiveComplex K ε hK f (fun _ ↦ by infer_instance)

end Generic

-- The finite-resolution layer does not import its later Koszul consumer.
/-- error: -/
#guard_msgs (error, substring := true) in
#check KoszulComplex.familyLiftToFiniteResolution

#print axioms CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex
#print axioms CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex_f_zero_comp
#print axioms CategoryTheory.Abelian.FiniteResolution.liftFromProjectiveComplex_commutes

end MathlibExtTest.Algebra.Homology.FiniteResolutionProjectiveComplexLiftTests
