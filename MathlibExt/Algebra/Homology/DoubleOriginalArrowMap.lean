/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.Homology.Double

/-!
# Actual native integer-double map of an original arrow square

An original commuting square gives a native cochain map between the
actual integer doubles, through the native double-map constructor.
The original object components are retained under the two native term
Isos. Identity and composition are proved at these components, with no
expected cochain map or homology square as input.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

universe u v

namespace HomologicalComplex

variable {C : Type u} [Category.{v} C] [HasZeroMorphisms C] [HasZeroObject C]
  {X₀ X₁ Y₀ Y₁ Z₀ Z₁ : C} {f : X₀ ⟶ X₁} {g : Y₀ ⟶ Y₁} {h : Z₀ ⟶ Z₁}

/-- **Actual native integer-double map of an original commuting square.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C$ with zero morphisms and a zero object and independent universes, original
$f:X_0\to X_1$, $g:Y_0\to Y_1$, and $p:X_0\to Y_0$, $q:X_1\to Y_1$
with $f;q=p;g$. The native constructor gives an actual cochain map
$\operatorname{double}(f)\to\operatorname{double}(g)$ in degrees $0,1$,
with the same original component maps and native zero terms elsewhere.

Source: derived here.
-/
def doubleOriginalArrowMap (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (w : f ≫ q = p ≫ g) :
    double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) ⟶
      double g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) :=
  mkHomFromDouble
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)
    (p ≫ (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv)
    (q ≫ (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv)
    (by
      rw [double_d g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      simpa only [Category.assoc] using congrArg
        (fun a => a ≫
          (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv)
        w.symm)
    (by
      intro k hk
      simp only [double_d_eq_zero₀ g
        (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) 1 k (by decide), comp_zero])

/-- **The actual native arrow map has the original degree-zero component.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above. Its degree-zero component is
$e_0^f;p;(e_0^g)^{-1}$, where $e_0$ is the native source-term Iso.

Source: derived here.
-/
theorem doubleOriginalArrowMap_zero (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    (doubleOriginalArrowMap p q w).f 0 =
      (doubleXIso₀ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).hom ≫ p ≫
        (doubleXIso₀ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)).inv := by
  exact mkHomFromDouble_f₀ _ _ _ _ _ _

/-- **The actual native arrow map has the original degree-one component.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,p,q,w$ as above. Its degree-one component is
$e_1^f;q;(e_1^g)^{-1}$, where $e_1$ is the native target-term Iso.

Source: derived here.
-/
theorem doubleOriginalArrowMap_one (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁)
    (w : f ≫ q = p ≫ g) :
    (doubleOriginalArrowMap p q w).f 1 =
      (doubleXIso₁ f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).hom ≫ q ≫
        (doubleXIso₁ g (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide)).inv := by
  exact mkHomFromDouble_f₁ _ _ _ _ _ _

/-- **The actual native arrow map preserves the original identity square.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f$ as above. The map of $p=1_{X_0},q=1_{X_1}$ is
the native cochain identity of $\operatorname{double}(f)$.

Source: derived here.
-/
theorem doubleOriginalArrowMap_id :
    doubleOriginalArrowMap (𝟙 X₀) (𝟙 X₁) (by simp) =
      𝟙 (double f (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)) := by
  apply from_double_hom_ext
  · rw [doubleOriginalArrowMap_zero]
    simp only [Category.id_comp, Iso.hom_inv_id, HomologicalComplex.id_f]
  · rw [doubleOriginalArrowMap_one]
    simp only [Category.id_comp, Iso.hom_inv_id, HomologicalComplex.id_f]

/-- **Actual native arrow maps compose through the original matching object maps.**
Local data: $C$ is a category with zero morphisms and a zero object, in independent universes.
The named original arrows are $f:X_0\to X_1$, $g:Y_0\to Y_1$ (and $h:Z_0\to Z_1$ if used).
Their actual native integer doubles have the named original objects in degrees $0,1$.
An input square consists of the named $p,q$ with $f;q=p;g$; all displayed maps are original maps.

Fix $C,f,g,h$ as above and original squares $(p,q):f\to g$, $(r,s):g\to h$.
The actual native maps compose to the map of $(p;r,q;s)$, with the composite
original arrow square earned by association and the two supplied input squares.

Source: derived here.
-/
theorem doubleOriginalArrowMap_comp (p : X₀ ⟶ Y₀) (q : X₁ ⟶ Y₁) (w : f ≫ q = p ≫ g)
    (r : Y₀ ⟶ Z₀) (s : Y₁ ⟶ Z₁) (w' : g ≫ s = r ≫ h) :
    doubleOriginalArrowMap p q w ≫ doubleOriginalArrowMap r s w' =
      doubleOriginalArrowMap (p ≫ r) (q ≫ s) (by
        rw [← Category.assoc, w, Category.assoc, w', ← Category.assoc]) := by
  apply from_double_hom_ext
  · rw [HomologicalComplex.comp_f, doubleOriginalArrowMap_zero,
      doubleOriginalArrowMap_zero, doubleOriginalArrowMap_zero]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]
  · rw [HomologicalComplex.comp_f, doubleOriginalArrowMap_one,
      doubleOriginalArrowMap_one, doubleOriginalArrowMap_one]
    simp only [Category.assoc, Iso.inv_hom_id_assoc]

end HomologicalComplex
