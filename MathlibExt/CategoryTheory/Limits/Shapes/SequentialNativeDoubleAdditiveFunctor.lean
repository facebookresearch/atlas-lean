/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Limits.Shapes.ZeroObjects

/-!
# Native additive-functor comparison for actual integer double complexes

The mapped native two-term complex is isomorphic to the native double of
the mapped morphism. The term isomorphisms use only the actual native
double term Isos and preservation of zero morphisms. No preservation of
products, kernels, cokernels or homology is needed.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v uD vD

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C]
  {D : Type uD} [Category.{vD} D] [Preadditive D] [HasZeroObject D]
  (F : C ⥤ D) [F.Additive]

/-- **Actual native term comparison for an additive functor on an integer double.**
Here $C,D$ are preadditive with zero objects, $F:C\to D$ is additive,
$f:X_0\to X_1$ is an actual morphism and $k\in\mathbb Z$. The comparison
$F(\operatorname{double}(f)^{k})\cong\operatorname{double}(F(f))^{k}$ uses the
native term Isos in degrees zero and one and the actual zero objects elsewhere.

Source: derived here.
-/
def doubleAdditiveTermIso {X₀ X₁ : C} (f : X₀ ⟶ X₁) (k : ℤ) :
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl))).X k ≅
    (double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).X k := by
  let K := double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  let L := double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
  exact if hk₀ : k = 0 then
    F.mapIso (K.XIsoOfEq hk₀) ≪≫
      F.mapIso (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≪≫
      (doubleXIso₀ (F.map f)
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).symm ≪≫
      L.XIsoOfEq hk₀.symm
  else if hk₁ : k = 1 then
    F.mapIso (K.XIsoOfEq hk₁) ≪≫
      F.mapIso (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
        (by decide : (0 : ℤ) ≠ 1)) ≪≫
      (doubleXIso₁ (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
        (by decide : (0 : ℤ) ≠ 1)).symm ≪≫ L.XIsoOfEq hk₁.symm
  else by
    have hK : IsZero (K.X k) := isZero_double_X f
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) k hk₀ hk₁
    have hFK : IsZero (F.obj (K.X k)) := by
      apply (IsZero.iff_id_eq_zero _).2
      rw [← F.map_id, hK.eq_of_src (𝟙 (K.X k)) 0, F.map_zero]
    have hL : IsZero (L.X k) := isZero_double_X (F.map f)
      (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) k hk₀ hk₁
    exact hFK.iso hL

/-- **Degree-zero term comparison retains the native source-object Isos.**
$C,D$ are preadditive with zero objects, $F:C\to D$ is additive and
$f:X_0\to X_1$ is a morphism of $C$. The native doubles use degrees $0,1$.
Here $C,D,F,f:X_0\to X_1$ have the preceding local data.
Then $e_F^0=F(e_0^f);(e_0^{F(f)})^{-1}$ for the actual native double term Isos.

Source: derived here.
-/
theorem doubleAdditiveTermIso_zero {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    doubleAdditiveTermIso F f 0 =
      F.mapIso (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≪≫
      (doubleXIso₀ (F.map f)
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).symm := by
  apply Iso.ext
  simp [doubleAdditiveTermIso, XIsoOfEq_rfl, Functor.mapIso]

/-- **Degree-one term comparison retains the native target-object Isos.**
$C,D$ are preadditive with zero objects, $F:C\to D$ is additive and
$f:X_0\to X_1$ is a morphism of $C$. The native doubles use degrees $0,1$.
Here $C,D,F,f:X_0\to X_1$ have the preceding local data.
Then $e_F^1=F(e_1^f);(e_1^{F(f)})^{-1}$ for the actual native double term Isos.

Source: derived here.
-/
theorem doubleAdditiveTermIso_one {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    doubleAdditiveTermIso F f 1 =
      F.mapIso (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
        (by decide : (0 : ℤ) ≠ 1)) ≪≫
      (doubleXIso₁ (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
        (by decide : (0 : ℤ) ≠ 1)).symm := by
  apply Iso.ext
  simp [doubleAdditiveTermIso, XIsoOfEq_rfl, Functor.mapIso]

/-- **An additive functor carries an actual native integer double to the mapped double.**
Here $C,D$ are preadditive with zero objects, $F:C\to D$ is additive and
$f:X_0\to X_1$. The actual native Iso is
$F_*(\operatorname{double}(f))\cong\operatorname{double}(F(f))$.
Its two nonzero-degree components are the native term comparisons above.

Source: derived here.
-/
def doubleAdditiveFunctorIso {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    (F.mapHomologicalComplex (ComplexShape.up ℤ)).obj
        (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) ≅
      double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  isoOfComponents (doubleAdditiveTermIso F f) (by
    intro i j hij
    change (doubleAdditiveTermIso F f i).hom ≫
        (double (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).d i j =
      F.map ((double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).d i j) ≫
        (doubleAdditiveTermIso F f j).hom
    by_cases hi : i = 0
    · subst i
      have hj : j = 1 := by
        change (0 : ℤ) + 1 = j at hij
        simpa only [zero_add] using hij.symm
      subst j
      have hcancel :
          F.map (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
              (by decide : (0 : ℤ) ≠ 1)).inv ≫
            F.map (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
              (by decide : (0 : ℤ) ≠ 1)).hom ≫
            (doubleXIso₁ (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
              (by decide : (0 : ℤ) ≠ 1)).inv =
          (doubleXIso₁ (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
            (by decide : (0 : ℤ) ≠ 1)).inv := by
        rw [← Category.assoc, ← F.map_comp, Iso.inv_hom_id, F.map_id, Category.id_comp]
      simp only [doubleAdditiveTermIso_zero, doubleAdditiveTermIso_one,
        double_d (F.map f) (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
          (by decide : (0 : ℤ) ≠ 1),
        double_d f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)
          (by decide : (0 : ℤ) ≠ 1),
        Iso.trans_hom, Iso.symm_hom, Functor.mapIso_hom, F.map_comp,
        Category.assoc, Iso.inv_hom_id_assoc, hcancel]
    · rw [double_d_eq_zero₀ (F.map f)
          (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) i j hi,
        double_d_eq_zero₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) i j hi,
        F.map_zero, comp_zero, zero_comp])

/-- **The actual native double/functor Iso has the displayed degree-zero hom component.**
$C,D$ are preadditive with zero objects, $F:C\to D$ is additive and
$f:X_0\to X_1$ is a morphism of $C$. The native doubles use degrees $0,1$.
Here $C,D,F,f$ have the preceding local data. Then
$(\operatorname{doubleAdditiveFunctorIso}(F,f))^{0}= (e_F^0)^{\mathrm{hom}}$.

Source: derived here.
-/
@[simp]
theorem doubleAdditiveFunctorIso_hom_zero {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    (doubleAdditiveFunctorIso F f).hom.f 0 = (doubleAdditiveTermIso F f 0).hom := rfl

/-- **The actual native double/functor Iso has the displayed degree-one hom component.**
$C,D$ are preadditive with zero objects, $F:C\to D$ is additive and
$f:X_0\to X_1$ is a morphism of $C$. The native doubles use degrees $0,1$.
Here $C,D,F,f$ have the preceding local data. Then
$(\operatorname{doubleAdditiveFunctorIso}(F,f))^{1}= (e_F^1)^{\mathrm{hom}}$.

Source: derived here.
-/
@[simp]
theorem doubleAdditiveFunctorIso_hom_one {X₀ X₁ : C} (f : X₀ ⟶ X₁) :
    (doubleAdditiveFunctorIso F f).hom.f 1 = (doubleAdditiveTermIso F f 1).hom := rfl

end HomologicalComplex
