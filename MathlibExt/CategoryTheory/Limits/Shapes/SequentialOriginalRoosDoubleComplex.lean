/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialLimOne
public import Mathlib.Algebra.Homology.Double
public import Mathlib.Algebra.Homology.ShortComplex.HomologicalComplex

/-!
# Native integer cochain realization of the original Roos difference

Mathlib's actual double complex places the original product difference in
degrees zero and one. The two native term isomorphisms retain the actual
product objects. A genuine tower coefficient gives a native cochain map,
whose identity and composition laws are proved on those two terms.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **The actual original integer Roos cochain complex.**
Here $C$ is preadditive with a zero object and countable products, and
$A:\mathbb N^{\mathrm{op}}\to C$ is an inverse sequence. The native complex
$\mathcal R(A)=\operatorname{double}(D_A;0,1)$ has the actual original difference
$D_A:P(A)\to P(A)$ in integer cochain degrees zero and one.

Source: derived here.
-/
def originalRoosComplex (A : ℕᵒᵖ ⥤ C) : CochainComplex C ℤ :=
  HomologicalComplex.double (c := ComplexShape.up ℤ) (i₀ := (0 : ℤ)) (i₁ := 1)
    (sequentialDifference A) (by rfl)

/-- **The native degree-zero term is the actual original product.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,\mathcal R(A)$ have the preceding local data. The native term Iso is
$e_0^A:\mathcal R(A)^0\cong P(A)$.

Source: derived here.
-/
def originalRoosTermZero (A : ℕᵒᵖ ⥤ C) : (originalRoosComplex A).X 0 ≅ sequentialProduct A :=
  HomologicalComplex.doubleXIso₀ (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl)

/-- **The native degree-one term is the actual original defect product.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,\mathcal R(A)$ have the preceding local data. The native term Iso is
$e_1^A:\mathcal R(A)^1\cong P(A)$.

Source: derived here.
-/
def originalRoosTermOne (A : ℕᵒᵖ ⥤ C) : (originalRoosComplex A).X 1 ≅ sequentialProduct A :=
  HomologicalComplex.doubleXIso₁ (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)

/-- **The native cochain differential has the original product characteristic.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,e_0^A,e_1^A$ have the preceding local data. Then
$d_{\mathcal R(A)}^{0,1}=e_0^A;D_A;(e_1^A)^{-1}$.

Source: derived here.
-/
theorem originalRoosComplex_d (A : ℕᵒᵖ ⥤ C) :
    (originalRoosComplex A).d 0 1 =
      (originalRoosTermZero A).hom ≫ sequentialDifference A ≫ (originalRoosTermOne A).inv :=
  HomologicalComplex.double_d (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)

/-- **Every other original integer cochain term is zero.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A$ have the preceding local data and $n\in\mathbb Z$ satisfies $n\ne0,1$.
Then the actual native term $\mathcal R(A)^n$ is a zero object.

Source: derived here.
-/
theorem originalRoosComplex_isZero (A : ℕᵒᵖ ⥤ C) (n : ℤ) (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) :
    IsZero ((originalRoosComplex A).X n) :=
  HomologicalComplex.isZero_double_X (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) n hn₀ hn₁

/-- **Every original differential with source degree other than zero vanishes.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A$ have the preceding local data and $a,b\in\mathbb Z$ with $a\ne0$.
Then $d_{\mathcal R(A)}^{a,b}=0$.

Source: derived here.
-/
theorem originalRoosComplex_d_zero_source (A : ℕᵒᵖ ⥤ C) (a b : ℤ) (ha : a ≠ 0) :
    (originalRoosComplex A).d a b = 0 :=
  HomologicalComplex.double_d_eq_zero₀ (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) a b ha

/-- **Every original differential with target degree other than one vanishes.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A$ have the preceding local data and $a,b\in\mathbb Z$ with $b\ne1$.
Then $d_{\mathcal R(A)}^{a,b}=0$.

Source: derived here.
-/
theorem originalRoosComplex_d_zero_target (A : ℕᵒᵖ ⥤ C) (a b : ℤ) (hb : b ≠ 1) :
    (originalRoosComplex A).d a b = 0 :=
  HomologicalComplex.double_d_eq_zero₁ (sequentialDifference A)
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) a b hb

/-- **An actual original tower coefficient gives a native cochain map.**
Here $C$ has the preceding hypotheses, $A,B:\mathbb N^{\mathrm{op}}\to C$ and
$f:A\to B$ is an actual natural transformation. The native map
$\mathcal R(f):\mathcal R(A)\to\mathcal R(B)$ has components
$e_0^A;P(f);(e_0^B)^{-1}$ and $e_1^A;P(f);(e_1^B)^{-1}$.

Source: derived here.
-/
def originalRoosComplexMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    originalRoosComplex A ⟶ originalRoosComplex B :=
  HomologicalComplex.mkHomFromDouble
    (show (ComplexShape.up ℤ).Rel (0 : ℤ) 1 from rfl) (by decide : (0 : ℤ) ≠ 1)
    (sequentialProductMap f ≫ (originalRoosTermZero B).inv)
    (sequentialProductMap f ≫ (originalRoosTermOne B).inv)
    (by
      rw [originalRoosComplex_d]
      simp only [Category.assoc, Iso.inv_hom_id_assoc]
      exact sequentialDifference_naturality_assoc f (originalRoosTermOne B).inv)
    (by
      intro k hk
      rw [originalRoosComplex_d_zero_source B 1 k (by decide : (1 : ℤ) ≠ 0), comp_zero])

/-- **The native degree-zero coefficient has its actual original product readout.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f$ have the preceding local data. Then
$\mathcal R(f)^0=e_0^A;P(f);(e_0^B)^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosComplexMap_zero {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    (originalRoosComplexMap f).f 0 =
      (originalRoosTermZero A).hom ≫ sequentialProductMap f ≫ (originalRoosTermZero B).inv := by
  simp only [originalRoosComplexMap, HomologicalComplex.mkHomFromDouble_f₀,
    originalRoosTermZero]

/-- **The native degree-one coefficient has its actual original defect-product readout.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f$ have the preceding local data. Then
$\mathcal R(f)^1=e_1^A;P(f);(e_1^B)^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosComplexMap_one {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B) :
    (originalRoosComplexMap f).f 1 =
      (originalRoosTermOne A).hom ≫ sequentialProductMap f ≫ (originalRoosTermOne B).inv := by
  simp only [originalRoosComplexMap, HomologicalComplex.mkHomFromDouble_f₁,
    originalRoosTermOne]

/-- **Identity coefficients retain the actual native original complex.**
Here $C$ has the preceding hypotheses and $A$ is an inverse sequence.
Then $\mathcal R(1_A)=1_{\mathcal R(A)}$.

Source: derived here.
-/
theorem originalRoosComplexMap_id (A : ℕᵒᵖ ⥤ C) :
    originalRoosComplexMap (𝟙 A) = 𝟙 (originalRoosComplex A) := by
  apply HomologicalComplex.from_double_hom_ext
  · simp only [HomologicalComplex.id_f, originalRoosComplexMap_zero,
      sequentialProductMap_id, Category.id_comp,
      Iso.hom_inv_id]
  · simp only [HomologicalComplex.id_f, originalRoosComplexMap_one,
      sequentialProductMap_id, Category.id_comp,
      Iso.hom_inv_id]

/-- **Actual native original cochain coefficients compose in their original order.**
Here $C$ has the preceding hypotheses, $A,B,E$ are inverse sequences and
$f:A\to B$, $g:B\to E$ are actual natural transformations.
Then $\mathcal R(f);\mathcal R(g)=\mathcal R(f;g)$.

Source: derived here.
-/
theorem originalRoosComplexMap_comp {A B E : ℕᵒᵖ ⥤ C} (f : A ⟶ B) (g : B ⟶ E) :
    originalRoosComplexMap f ≫ originalRoosComplexMap g = originalRoosComplexMap (f ≫ g) := by
  apply HomologicalComplex.from_double_hom_ext
  · simp only [HomologicalComplex.comp_f, originalRoosComplexMap_zero, Category.assoc,
      Iso.inv_hom_id_assoc, sequentialProductMap_comp_assoc]
  · simp only [HomologicalComplex.comp_f, originalRoosComplexMap_one, Category.assoc,
      Iso.inv_hom_id_assoc, sequentialProductMap_comp_assoc]

/-- **The native original Roos construction is an actual coefficient functor.**
Here $C$ is preadditive with a zero object and countable products.
The functor $\mathcal R:(\mathbb N^{\mathrm{op}}\to C)\to\operatorname{CochainComplex}(C,\mathbb Z)$
uses the original difference and the actual native cochain maps.

Source: derived here.
-/
def originalRoosComplexFunctor : (ℕᵒᵖ ⥤ C) ⥤ CochainComplex C ℤ where
  obj := originalRoosComplex
  map := originalRoosComplexMap
  map_id := originalRoosComplexMap_id
  map_comp f g := (originalRoosComplexMap_comp f g).symm

end CategoryTheory.Limits
