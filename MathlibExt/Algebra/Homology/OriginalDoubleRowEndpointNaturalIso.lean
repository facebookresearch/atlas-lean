/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.OriginalDoubleCoefficientRowFunctor

/-!
# Actual original row natural Isos at the native double endpoints

Degree-zero and degree-one evaluation of the actual native double-row
functor are naturally isomorphic to the original source and target row
functors on the Arrow category of short complexes. The naturality
proofs retain each actual component of the original row square.
No endpoint model or natural Iso is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable (C : Type u) [Category.{v} C] [Abelian C]

/-- **Actual degree-zero double-row natural Iso to the original source row.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix abelian $C$ with independent universes. The actual native double-row functor
$\mathcal B:\operatorname{Arrow}(\operatorname{ShortComplex}C)\to
\operatorname{ShortComplex}(\operatorname{CochainComplex}_{\mathbb Z}C)$
has native degree-zero evaluation naturally isomorphic to the original source-row functor.
The components are the actual native term Isos, retaining original row coefficient maps.

Source: derived here.
-/
def originalDoubleRowZeroNatIso :
    originalDoubleRowFunctor ⋙ (eval C (ComplexShape.up ℤ) 0).mapShortComplex ≅
      (Arrow.leftFunc : Arrow (ShortComplex C) ⥤ ShortComplex C) :=
  NatIso.ofComponents (fun a => originalDoubleShortComplexZeroIso a.hom) (by
    intro a b σ
    apply ShortComplex.hom_ext
    · change (originalDoubleRowMapOne σ.left σ.right (Arrow.w σ).symm).f 0 ≫
          (doubleXIso₀ b.hom.τ₁ _).hom =
        (doubleXIso₀ a.hom.τ₁ _).hom ≫ σ.left.τ₁
      rw [originalDoubleRowMapOne, doubleOriginalArrowMap_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (originalDoubleRowMapTwo σ.left σ.right (Arrow.w σ).symm).f 0 ≫
          (doubleXIso₀ b.hom.τ₂ _).hom =
        (doubleXIso₀ a.hom.τ₂ _).hom ≫ σ.left.τ₂
      rw [originalDoubleRowMapTwo, doubleOriginalArrowMap_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (originalDoubleRowMapThree σ.left σ.right (Arrow.w σ).symm).f 0 ≫
          (doubleXIso₀ b.hom.τ₃ _).hom =
        (doubleXIso₀ a.hom.τ₃ _).hom ≫ σ.left.τ₃
      rw [originalDoubleRowMapThree, doubleOriginalArrowMap_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Actual degree-one double-row natural Iso to the original target row.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,\mathcal B$ as above. Native degree-one evaluation is naturally isomorphic
to the original target-row functor on actual short-complex arrows.
Its components retain the original row maps through the native degree-one term Isos.

Source: derived here.
-/
def originalDoubleRowOneNatIso :
    originalDoubleRowFunctor ⋙ (eval C (ComplexShape.up ℤ) 1).mapShortComplex ≅
      (Arrow.rightFunc : Arrow (ShortComplex C) ⥤ ShortComplex C) :=
  NatIso.ofComponents (fun a => originalDoubleShortComplexOneIso a.hom) (by
    intro a b σ
    apply ShortComplex.hom_ext
    · change (originalDoubleRowMapOne σ.left σ.right (Arrow.w σ).symm).f 1 ≫
          (doubleXIso₁ b.hom.τ₁ _ (by decide)).hom =
        (doubleXIso₁ a.hom.τ₁ _ (by decide)).hom ≫ σ.right.τ₁
      rw [originalDoubleRowMapOne, doubleOriginalArrowMap_one]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (originalDoubleRowMapTwo σ.left σ.right (Arrow.w σ).symm).f 1 ≫
          (doubleXIso₁ b.hom.τ₂ _ (by decide)).hom =
        (doubleXIso₁ a.hom.τ₂ _ (by decide)).hom ≫ σ.right.τ₂
      rw [originalDoubleRowMapTwo, doubleOriginalArrowMap_one]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
    · change (originalDoubleRowMapThree σ.left σ.right (Arrow.w σ).symm).f 1 ≫
          (doubleXIso₁ b.hom.τ₃ _ (by decide)).hom =
        (doubleXIso₁ a.hom.τ₃ _ (by decide)).hom ≫ σ.right.τ₃
      rw [originalDoubleRowMapThree, doubleOriginalArrowMap_one]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **The actual degree-zero row natural Iso retains its original component chart.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C$ as above and an actual original short-complex arrow $a$.
The natural Iso component is the constructed native degree-zero row chart.

Source: derived here.
-/
theorem originalDoubleRowZeroNatIso_app (a : Arrow (ShortComplex C)) :
    (originalDoubleRowZeroNatIso C).app a = originalDoubleShortComplexZeroIso a.hom := rfl

/-- **The actual degree-one row natural Iso retains its original component chart.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,a$ as above. The natural Iso component is the constructed native degree-one row chart.

Source: derived here.
-/
theorem originalDoubleRowOneNatIso_app (a : Arrow (ShortComplex C)) :
    (originalDoubleRowOneNatIso C).app a = originalDoubleShortComplexOneIso a.hom := rfl

end HomologicalComplex
