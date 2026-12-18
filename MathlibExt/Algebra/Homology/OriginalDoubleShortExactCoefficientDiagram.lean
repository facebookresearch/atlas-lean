/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.Algebra.Homology.DoubleOriginalArrowMap
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian

/-!
# Actual native two-term short exact complex from original coefficient diagrams

A morphism between two original short complexes gives a short complex
of the three native integer doubles of its component maps. The actual
degree-zero and degree-one short complexes are the original two rows,
through native term Isos. If those two rows are short exact, the native
degreewise criterion proves short exactness of the complex-valued row,
with zero terms elsewhere. No exact-functor premise is assumed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Abelian C]
  {S₀ S₁ : ShortComplex C}

private theorem actualDoubleZeroMap {X₀ X₁ Y₀ Y₁ : C}
    {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁} :
    doubleOriginalArrowMap (0 : X₀ ⟶ Y₀) (0 : X₁ ⟶ Y₁) (by simp) = 0 := by
  apply from_double_hom_ext
  · rw [doubleOriginalArrowMap_zero]
    simp only [zero_comp, comp_zero, HomologicalComplex.zero_f_apply]
  · rw [doubleOriginalArrowMap_one]
    simp only [zero_comp, comp_zero, HomologicalComplex.zero_f_apply]

/-- **Actual native complex-valued short complex of an original coefficient diagram.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix abelian $C$ with independent universes, original short complexes $S_0,S_1$ and
an actual morphism $\psi:S_0\to S_1$. Its components $f_i=\psi.\tau_i$ are original arrows.
The native maps of the two input squares give
$\operatorname{double}(f_1)\to\operatorname{double}(f_2)\to\operatorname{double}(f_3)$.
The original row zero-composition laws earn the native cochain zero composition.

Source: derived here.
-/
def originalDoubleShortComplexOfHom (ψ : S₀ ⟶ S₁) : ShortComplex (CochainComplex C ℤ) :=
  ShortComplex.mk
    (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂)
    (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃) (by
      rw [doubleOriginalArrowMap_comp, S₀.zero, S₁.zero]
      exact actualDoubleZeroMap)

/-- **The actual degree-zero native short complex is the original source row.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,S_0,S_1,\psi$ as above. Native degree-zero term Isos give
$(\operatorname{doubleRow}\psi)^0\cong S_0$,
with the original source-row maps unchanged.

Source: derived here.
-/
def originalDoubleShortComplexZeroIso (ψ : S₀ ⟶ S₁) :
    (originalDoubleShortComplexOfHom ψ).map (eval C (ComplexShape.up ℤ) 0) ≅ S₀ :=
  ShortComplex.isoMk
    (doubleXIso₀ ψ.τ₁ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (doubleXIso₀ ψ.τ₂ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (doubleXIso₀ ψ.τ₃ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))
    (by
      change (doubleXIso₀ ψ.τ₁ _).hom ≫ S₀.f =
        (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂).f 0 ≫ (doubleXIso₀ ψ.τ₂ _).hom
      rw [doubleOriginalArrowMap_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by
      change (doubleXIso₀ ψ.τ₂ _).hom ≫ S₀.g =
        (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃).f 0 ≫ (doubleXIso₀ ψ.τ₃ _).hom
      rw [doubleOriginalArrowMap_zero]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **The actual degree-one native short complex is the original target row.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,S_0,S_1,\psi$ as above. Native degree-one term Isos give
$(\operatorname{doubleRow}\psi)^1\cong S_1$,
with the original target-row maps unchanged.

Source: derived here.
-/
def originalDoubleShortComplexOneIso (ψ : S₀ ⟶ S₁) :
    (originalDoubleShortComplexOfHom ψ).map (eval C (ComplexShape.up ℤ) 1) ≅ S₁ :=
  ShortComplex.isoMk
    (doubleXIso₁ ψ.τ₁ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide))
    (doubleXIso₁ ψ.τ₂ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide))
    (doubleXIso₁ ψ.τ₃ (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide))
    (by
      change (doubleXIso₁ ψ.τ₁ _ (by decide)).hom ≫ S₁.f =
        (doubleOriginalArrowMap S₀.f S₁.f ψ.comm₁₂).f 1 ≫
          (doubleXIso₁ ψ.τ₂ _ (by decide)).hom
      rw [doubleOriginalArrowMap_one]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])
    (by
      change (doubleXIso₁ ψ.τ₂ _ (by decide)).hom ≫ S₁.g =
        (doubleOriginalArrowMap S₀.g S₁.g ψ.comm₂₃).f 1 ≫
          (doubleXIso₁ ψ.τ₃ _ (by decide)).hom
      rw [doubleOriginalArrowMap_one]
      simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id])

/-- **Actual native short exactness of the two-term original coefficient diagram.**
Local data: $C$ is abelian with independent universes, $S_0,S_1$ are original short complexes,
and $\psi:S_0\to S_1$ is an actual coefficient diagram with component arrows $f_i=\psi.\tau_i$.
Its native double row is $\mathcal B(\psi)=[\operatorname{double}(f_1)\to
\operatorname{double}(f_2)\to\operatorname{double}(f_3)]$; $h_0,h_1$ name original row short
exactness.

Fix $C,S_0,S_1,\psi$ as above and actual short exactness proofs for both original rows.
Then the native complex-valued short complex
$\operatorname{double}(f_1)\to\operatorname{double}(f_2)\to\operatorname{double}(f_3)$
is short exact by the native degreewise criterion. No result-predicate or exact-functor premise
is supplied for this new row; its two supported degrees are the original rows and all others are
zero.

Source: derived here.
-/
theorem originalDoubleShortComplexOfHom_shortExact (ψ : S₀ ⟶ S₁)
    (h₀ : S₀.ShortExact) (h₁ : S₁.ShortExact) :
    (originalDoubleShortComplexOfHom ψ).ShortExact := by
  apply shortExact_of_degreewise_shortExact
  intro n
  by_cases hn0 : n = 0
  · subst n
    exact ShortComplex.shortExact_of_iso (originalDoubleShortComplexZeroIso ψ).symm h₀
  by_cases hn1 : n = 1
  · subst n
    exact ShortComplex.shortExact_of_iso (originalDoubleShortComplexOneIso ψ).symm h₁
  let Sn := (originalDoubleShortComplexOfHom ψ).map (eval C (ComplexShape.up ℤ) n)
  have hX₁ : IsZero Sn.X₁ := isZero_double_X ψ.τ₁
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n hn0 hn1
  have hX₂ : IsZero Sn.X₂ := isZero_double_X ψ.τ₂
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n hn0 hn1
  have hX₃ : IsZero Sn.X₃ := isZero_double_X ψ.τ₃
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n hn0 hn1
  exact ShortComplex.ShortExact.mk' (ShortComplex.exact_of_isZero_X₂ hX₂)
    (mono_of_source_iso_zero Sn.f hX₁.isoZero) (epi_of_target_iso_zero Sn.g hX₃.isoZero)

end HomologicalComplex
