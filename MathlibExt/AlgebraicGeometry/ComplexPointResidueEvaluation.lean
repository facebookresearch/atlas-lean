/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Regular functions at a scheme-valued complex point

The residue-field map induced by a complex point sends every germ to its value. It is
surjective since the point is a section over `Spec ℂ`, and injective since its domain is a field.
-/

public noncomputable section

namespace MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics

open CategoryTheory _root_.AlgebraicGeometry Opposite
open MathlibExt.AlgebraicGeometry ComplexAnalytification
open scoped AlgebraicGeometry

private abbrev origin : Spec (.of ℂ) := Classical.choice inferInstance

private def residueValue {Y : Over (Spec (.of ℂ))} (p : ComplexPoints Y.hom) :
    Y.left.residueField p.schemePoint ⟶ CommRingCat.of ℂ :=
  p.hom.residueFieldMap origin ≫ (Scheme.Spec.residueFieldIsoOfField origin).hom

private theorem evalAtTop (W : (Spec (.of ℂ)).Opens) (hw : W = ⊤) (hq : origin ∈ W) :
    (Spec (.of ℂ)).evaluation W origin hq ≫ (Scheme.Spec.residueFieldIsoOfField origin).hom =
      (Spec (.of ℂ)).presheaf.map (homOfLE hw.ge).op ≫ (Scheme.ΓSpecIso (.of ℂ)).hom := by
  subst W
  change (Spec (.of ℂ)).Γevaluation origin ≫ _ = _
  simp [Scheme.Spec.residueFieldIsoOfField]

private theorem regularValue {Y : Over (Spec (.of ℂ))} (p : ComplexPoints Y.hom)
    (U : Y.left.Opens) (s : Γ(Y.left,U)) (hp : p.Mem U) :
    residueValue p (Y.left.evaluation U p.schemePoint
      ((ComplexPoints.schemePoint_mem_iff p U).mpr hp) s) = ComplexPoints.eval s p hp := by
  have hh : p.hom origin ∈ U := (ComplexPoints.mem_iff origin).mp hp
  calc
    _ = (Scheme.Spec.residueFieldIsoOfField origin).hom
          ((Spec (.of ℂ)).evaluation (p.hom ⁻¹ᵁ U) origin hh (p.hom.app U s)) :=
      congrArg (fun a ↦ (Scheme.Spec.residueFieldIsoOfField origin).hom a)
        (Scheme.evaluation_naturality_apply p.hom origin hh s)
    _ = _ := congrArg (fun f : Γ(Spec (.of ℂ), p.hom ⁻¹ᵁ U) ⟶ CommRingCat.of ℂ ↦
      f (p.hom.app U s)) (evalAtTop _ hp hh)

private theorem scalarValue {Y : Over (Spec (.of ℂ))} (p : ComplexPoints Y.hom) (a : ℂ) :
    residueValue p (BerkovichAnalytification.scalarMap ℂ Y p.schemePoint a) = a := by
  have htop : Y.hom.appLE ⊤ ⊤ (by simp) = Y.hom.appTop :=
    Scheme.Hom.appLE_eq_app Y.hom
  have hu := regularValue p ⊤ (ComplexPoints.constHom (y := Y.hom) ⊤ a) p.mem_top
  rw [ComplexPoints.eval_constHom] at hu
  change residueValue p (Y.left.Γevaluation p.schemePoint
    (Y.hom.appLE ⊤ ⊤ _ ((Scheme.ΓSpecIso (.of ℂ)).inv a))) = a at hu
  rw [htop] at hu
  exact hu

/-- For a complex point `p` of a scheme `Y` over `ℂ`, with image `x`, the residue map induced by
`p` identifies `κ(x)` with `ℂ`. It sends each structural scalar to itself and the residue of every
regular section on a neighbourhood of `x` to its value at `p`. -/
def complexPointDictionary (Y : Over (Spec (.of ℂ))) : PointDictionary Y where
  residue p := RingEquiv.ofBijective (residueValue p).hom
    ⟨(residueValue p).hom.injective, fun a ↦ ⟨_, scalarValue p a⟩⟩
  scalars := scalarValue
  regular _ _ _ _ := regularValue _ _ _ _

end MathlibExt.AlgebraicGeometry.ArithmeticModelHermitianMetrics
