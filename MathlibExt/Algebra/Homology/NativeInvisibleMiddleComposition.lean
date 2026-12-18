/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Algebra.Homology.NativeInvisibleMiddleAdditive

/-!
# Original invisible-coefficient composition retains the actual image-to-coimage transition

The native target image inclusion followed by the source coimage
projection is the actual transition for composing middle factors.
It retains the original coefficient order and the existing comparison map.
-/

@[expose] public noncomputable section

set_option autoImplicit false

universe uC vC

namespace MathlibExt.BoundaryInvisible

open CategoryTheory CategoryTheory.Limits

variable {C : Type uC} [Category.{vC} C] [Preadditive C] [HasKernels C] [HasCokernels C]
variable {X Y Z : C}

/-- **Original invisible coefficients compose in the original ambient order.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For \(f\) invisible from \(d:X\to X\) to \(e:Y\to Y\), and \(g\) invisible
from \(e\) to \(t:Z\to Z\), the actual \(f\gg g\) is invisible from \(d\) to \(t\).
The original intertwining and zero-boundary equations are retained.

Source: derived here.
-/
def invisibleCoefficientComp (d : X ⟶ X) (e : Y ⟶ Y) (t : Z ⟶ Z)
    (f : invisibleCoefficients d e) (g : invisibleCoefficients e t) :
    invisibleCoefficients d t := ⟨f.val ≫ g.val, by
      refine ⟨?_, ?_, ?_⟩
      · rw [← Category.assoc, f.property.1, Category.assoc, g.property.1, ← Category.assoc]
      · rw [← Category.assoc, f.property.2.1, zero_comp]
      · rw [Category.assoc, g.property.2.2, comp_zero]⟩

/-- **The actual middle composition uses the original native image-coimage transition.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

Writing \(\delta_e=\iota_e\pi_e:\mathrm{im}\,e\to\mathrm{coim}\,e\),
the original composition satisfies \(m_{f\gg g}=m_f\delta_em_g\).
No image/coimage identification or result-isomorphism premise is introduced.

Source: derived here.
-/
theorem invisibleMiddle_comp (d : X ⟶ X) (e : Y ⟶ Y) (t : Z ⟶ Z)
    (f : invisibleCoefficients d e) (g : invisibleCoefficients e t) :
    invisibleMiddleAddMonoidHom d t (invisibleCoefficientComp d e t f g) =
      invisibleMiddleAddMonoidHom d e f ≫
        (Abelian.image.ι e ≫ Abelian.coimage.π e) ≫
          invisibleMiddleAddMonoidHom e t g := by
  exact (invisibleMiddle_unique d t (f.val ≫ g.val)
    (invisibleCoefficientComp d e t f g).property.2.1
    (invisibleCoefficientComp d e t f g).property.2.2
    (invisibleMiddleAddMonoidHom d e f ≫ (Abelian.image.ι e ≫ Abelian.coimage.π e) ≫
      invisibleMiddleAddMonoidHom e t g)
    (by
      calc
        Abelian.coimage.π d ≫ (invisibleMiddleAddMonoidHom d e f ≫
            (Abelian.image.ι e ≫ Abelian.coimage.π e) ≫
              invisibleMiddleAddMonoidHom e t g) ≫ Abelian.image.ι t =
            (Abelian.coimage.π d ≫ invisibleMiddleAddMonoidHom d e f ≫
              Abelian.image.ι e) ≫ (Abelian.coimage.π e ≫
                invisibleMiddleAddMonoidHom e t g ≫ Abelian.image.ι t) := by
          simp only [Category.assoc]
        _ = f.val ≫ g.val := by rw [invisibleMiddleAddMonoidHom_fac,
          invisibleMiddleAddMonoidHom_fac])).symm

/-- **The original operator middle coefficient uses the canonical native comparison.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

The actual subgroup element represented by \(d\) is sent to the existing
\(\gamma_d=\mathrm{coimageImageComparison}(d)\), whose factorization recovers \(d\).

Source: derived here.
-/
def invisibleDefectCoefficient (d : X ⟶ X) : invisibleCoefficients d d :=
  ⟨d, rfl, kernel.condition d, cokernel.condition d⟩

/-- **The canonical comparison is the actual original defect middle value.**
Fix a preadditive category \(C\) with native kernels and cokernels,
and original endomorphisms \(d:X\to X\), \(e:Y\to Y\).
Write \(\pi_d:X\to\mathrm{coim}\,d\) and \(\iota_e:\mathrm{im}\,e\to Y\)
for the actual native abelian coimage projection and image inclusion.

For the original \(d\), \(\Phi(d)=\gamma_d\), reusing the existing
native coimage-image comparison without a duplicate comparison constructor.

Source: derived here.
-/
theorem invisibleDefect_middle (d : X ⟶ X) :
    invisibleMiddleAddMonoidHom d d (invisibleDefectCoefficient d) =
      Abelian.coimageImageComparison d := invisibleMiddle_defect d

end MathlibExt.BoundaryInvisible
