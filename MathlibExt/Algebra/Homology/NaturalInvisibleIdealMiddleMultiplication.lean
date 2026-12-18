/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NaturalBoundaryIdealCoimageImageProbe
public import MathlibExt.Algebra.Homology.NativeInvisibleMiddleComposition

/-!
# Original invisible-ideal multiplication retains the native image-to-coimage transition

The actual ideal is closed under original endomorphism multiplication.
Its middle factors multiply in the original reversed End order
through the native image inclusion and coimage projection.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryObservation

open CategoryTheory CategoryTheory.Limits MathlibExt.BoundaryInvisible

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]

/-- **Original ideal multiplication uses the actual End composition order.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For \(f,g\in I_D\), the original product is \(fg\), with
\((fg).\mathrm{asHom}=g.\mathrm{asHom}\gg f.\mathrm{asHom}\).
The native ideal's left-absorption law proves membership of this original product.

Source: derived here.
-/
theorem invisibleIdeal_product_mem (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f g : boundaryInvisibleIdeal D X) : f.val * g.val ∈ boundaryInvisibleIdeal D X :=
  (boundaryInvisibleIdeal D X).mul_mem_left f.val g.property

/-- **The actual original ideal middle product retains its image-coimage transition.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

Writing \(\delta_d=\iota_d\pi_d:\mathrm{im}\,d\to\mathrm{coim}\,d\),
the native factor equation is \(\Phi_I(fg)=\Phi_I(g)\delta_d\Phi_I(f)\).
The reversed order is the actual End multiplication convention, not a commutativity assumption.

Source: derived here.
-/
theorem invisibleIdealMiddleProbe_mul (D : 𝟭 C ⟶ 𝟭 C) (X : C)
    (f g : boundaryInvisibleIdeal D X) :
    invisibleIdealMiddleProbe D X ⟨f.val * g.val, invisibleIdeal_product_mem D X f g⟩ =
      invisibleIdealMiddleProbe D X g ≫
        (Abelian.image.ι (D.app X) ≫ Abelian.coimage.π (D.app X)) ≫
          invisibleIdealMiddleProbe D X f := by
  have hfg : invisibleIdealOriginalCoefficient D X
      ⟨f.val * g.val, invisibleIdeal_product_mem D X f g⟩ =
      invisibleCoefficientComp (D.app X) (D.app X) (D.app X)
        (invisibleIdealOriginalCoefficient D X g) (invisibleIdealOriginalCoefficient D X f) := by
    apply Subtype.ext
    exact End.mul_asHom f.val g.val
  change invisibleMiddleAddMonoidHom _ _ (invisibleIdealOriginalCoefficient D X
    ⟨f.val * g.val, invisibleIdeal_product_mem D X f g⟩) = _
  rw [hfg, invisibleMiddle_comp] <;> rfl

/-- **The original ideal defect is observed as zero at both boundary rings.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

The actual \(d=D_X\) satisfies its native kernel and cokernel conditions,
so \(\mathrm{End.of}(d)\in I_D\), independently of whether \(d\) is itself zero.

Source: derived here.
-/
theorem originalDefect_mem_invisibleIdeal (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    End.of (D.app X) ∈ boundaryInvisibleIdeal D X := by
  apply (boundaryInvisibleIdeal_original_iff D X _).mpr
  exact (invisibleDefectCoefficient (D.app X)).property

/-- **The original defect middle factor is the canonical native coimage-image comparison.**
Fix a preadditive category \(C\) with native kernels and cokernels,
an actual natural coefficient family \(D:\mathrm{Id}_C\to\mathrm{Id}_C\),
and an original object \(X\). Write \(d=D_X\), with its original
native kernel \(K_d\), cokernel \(Q_d\), inclusion and projection.
Write \(\Omega_D(f)=(K(f),Q(f))\) and \(I_D=\ker\Omega_D\) for
the actual boundary observation and its original invisible ideal.

For the actual ideal element \(d\), its probe value is exactly the
existing \(\mathrm{coimageImageComparison}(d)\), reusing the native factory.

Source: derived here.
-/
theorem originalDefect_middleProbe (D : 𝟭 C ⟶ 𝟭 C) (X : C) :
    invisibleIdealMiddleProbe D X
      ⟨End.of (D.app X), originalDefect_mem_invisibleIdeal D X⟩ =
      Abelian.coimageImageComparison (D.app X) := invisibleMiddle_defect (D.app X)

end MathlibExt.BoundaryObservation
