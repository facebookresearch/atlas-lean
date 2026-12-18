/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosDoubleComplex
public import Mathlib.Algebra.Homology.Homotopy
public import Mathlib.Algebra.Homology.QuasiIso
public meta import Mathlib.Tactic.NormNum
public meta import Lean.Elab.Tactic.Omega

/-!
# Actual native cochain homotopies for original Roos product perturbations

A product morphism determines one nonzero degree-one-to-zero homotopy
component between the actual native double complexes. Mathlib's native
null-homotopic map constructs the cochain perturbation and proves the
homotopy. Identity coefficients give actual homotopy equivalences and
therefore native quasi-isomorphisms, without product-exactness hypotheses.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C] [Preadditive C]
  [HasZeroObject C] [HasCountableProducts C]

/-- **The actual degree-one-to-zero original product homotopy datum.**
Here $C$ is preadditive with a zero object and countable products, $A,B$ are inverse
sequences and $H:P(A)\to P(B)$ is an actual map. On the native integer complexes,
the only nonzero component is $e_1^A;H;(e_0^B)^{-1}$ from degree one to degree zero.

Source: derived here.
-/
def originalRoosHomotopyDatum {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    ∀ i j : ℤ, (ComplexShape.up ℤ).Rel j i →
      ((originalRoosComplex A).X i ⟶ (originalRoosComplex B).X j) :=
  fun i j hij => if hi : i = 1 then by
    have hj : j = 0 := by
      change j + 1 = i at hij
      omega
    exact ((originalRoosComplex A).XIsoOfEq hi).hom ≫
      (originalRoosTermOne A).hom ≫ H ≫ (originalRoosTermZero B).inv ≫
      ((originalRoosComplex B).XIsoOfEq hj.symm).hom
  else 0

/-- **The actual original homotopy datum has its unique nonzero-degree characteristic.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding local data. At degrees $(1,0)$,
$h_H^{1,0}=e_1^A;H;(e_0^B)^{-1}$.

Source: derived here.
-/
@[simp]
theorem originalRoosHomotopyDatum_one_zero {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B)
    (h : (ComplexShape.up ℤ).Rel (0 : ℤ) 1) :
    originalRoosHomotopyDatum H 1 0 h =
      (originalRoosTermOne A).hom ≫ H ≫ (originalRoosTermZero B).inv := by
  simp only [originalRoosHomotopyDatum, dif_pos rfl, HomologicalComplex.XIsoOfEq_rfl,
    Iso.refl_hom, Category.id_comp, Category.comp_id]

/-- **Every other source degree of the actual original homotopy datum is zero.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data, $i,j\in\mathbb Z$, $j+1=i$ and $i\ne1$.
Then the actual native component $h_H^{i,j}$ is zero.

Source: derived here.
-/
@[simp]
theorem originalRoosHomotopyDatum_zero {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) (i j : ℤ)
    (h : (ComplexShape.up ℤ).Rel j i) (hi : i ≠ 1) :
    originalRoosHomotopyDatum H i j h = 0 := by
  simp only [originalRoosHomotopyDatum, dif_neg hi]

/-- **Native null-homotopic cochain map of an actual original product homotopy.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data. The actual map
$N(H):\mathcal R(A)\to\mathcal R(B)$ is Mathlib's native
$\operatorname{nullHomotopicMap}'(h_H)$.

Source: derived here.
-/
def originalRoosNullMap {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosComplex A ⟶ originalRoosComplex B :=
  Homotopy.nullHomotopicMap' (originalRoosHomotopyDatum H)

/-- **The actual native null map has the original source derivative in degree zero.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data. Then
$N(H)^0=e_0^A;D_A;H;(e_0^B)^{-1}$.

Source: derived here.
-/
theorem originalRoosNullMap_zero {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalRoosNullMap H).f 0 = (originalRoosTermZero A).hom ≫
      sequentialDifference A ≫ H ≫ (originalRoosTermZero B).inv := by
  rw [originalRoosNullMap, Homotopy.nullHomotopicMap'_f
    (ComplexShape.up_mk (-1 : ℤ) 0 (by norm_num))
    (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))]
  simp only [originalRoosHomotopyDatum_one_zero,
    originalRoosHomotopyDatum_zero H 0 (-1) _ (by decide), zero_comp, add_zero,
    originalRoosComplex_d, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The actual native null map has the original target derivative in degree one.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data. Then
$N(H)^1=e_1^A;H;D_B;(e_1^B)^{-1}$.

Source: derived here.
-/
theorem originalRoosNullMap_one {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalRoosNullMap H).f 1 = (originalRoosTermOne A).hom ≫ H ≫
      sequentialDifference B ≫ (originalRoosTermOne B).inv := by
  rw [originalRoosNullMap, Homotopy.nullHomotopicMap'_f
    (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))
    (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))]
  simp only [originalRoosHomotopyDatum_one_zero,
    originalRoosHomotopyDatum_zero H 2 1 _ (by decide), comp_zero, zero_add,
    originalRoosComplex_d, Category.assoc, Iso.inv_hom_id_assoc]

/-- **The actual native null map vanishes at every other original degree.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data and $n\in\mathbb Z$ with $n\ne0,1$.
Then the actual map $N(H)^n$ is zero, since its native source term is a zero object.

Source: derived here.
-/
theorem originalRoosNullMap_other {A B : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct B) (n : ℤ)
    (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) : (originalRoosNullMap H).f n = 0 :=
  (originalRoosComplex_isZero A n hn₀ hn₁).eq_of_src _ _

/-- **The actual original perturbed native cochain map.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,H$ have the preceding data and $f:A\to B$ is an actual tower map.
Put $\mathcal R(f,H)=\mathcal R(f)+N(H)$, using native addition of cochain maps.

Source: derived here.
-/
def originalRoosPerturbedMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    originalRoosComplex A ⟶ originalRoosComplex B :=
  originalRoosComplexMap f + originalRoosNullMap H

/-- **The actual degree-zero perturbed cochain map has its original product formula.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f,H$ have the preceding data. Then
$\mathcal R(f,H)^0=e_0^A;(P(f)+D_A;H);(e_0^B)^{-1}$.

Source: derived here.
-/
theorem originalRoosPerturbedMap_zero {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalRoosPerturbedMap f H).f 0 = (originalRoosTermZero A).hom ≫
      (sequentialProductMap f + sequentialDifference A ≫ H) ≫
        (originalRoosTermZero B).inv := by
  simp only [originalRoosPerturbedMap, HomologicalComplex.add_f_apply,
    originalRoosComplexMap_zero, originalRoosNullMap_zero, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc]

/-- **The actual degree-one perturbed cochain map has its original defect formula.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f,H$ have the preceding data. Then
$\mathcal R(f,H)^1=e_1^A;(P(f)+H;D_B);(e_1^B)^{-1}$.

Source: derived here.
-/
theorem originalRoosPerturbedMap_one {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    (originalRoosPerturbedMap f H).f 1 = (originalRoosTermOne A).hom ≫
      (sequentialProductMap f + H ≫ sequentialDifference B) ≫
        (originalRoosTermOne B).inv := by
  simp only [originalRoosPerturbedMap, HomologicalComplex.add_f_apply,
    originalRoosComplexMap_one, originalRoosNullMap_one, Preadditive.comp_add,
    Preadditive.add_comp, Category.assoc]

/-- **The actual native cochain perturbation is homotopic to the original coefficient.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f,H$ have the preceding data. Native null-homotopy and addition give
$\mathcal R(f,H)\simeq\mathcal R(f)$, with the actual degree-one-to-zero product datum.

Source: derived here.
-/
def originalRoosPerturbedHomotopy {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) :
    Homotopy (originalRoosPerturbedMap f H) (originalRoosComplexMap f) :=
  ((Homotopy.refl (originalRoosComplexMap f)).add
    (Homotopy.nullHomotopy' (originalRoosHomotopyDatum H))).trans
      (Homotopy.ofEq (add_zero (originalRoosComplexMap f)))

/-- **The actual perturbation keeps every native cochain homology map.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,B,f,H$ have the preceding data, $n\in\mathbb Z$ and both native homology
objects in degree $n$ exist. Then
$H^n(\mathcal R(f,H))=H^n(\mathcal R(f))$ on the actual chosen homology objects.

Source: derived here.
-/
theorem originalRoosPerturbedHomologyMap {A B : ℕᵒᵖ ⥤ C} (f : A ⟶ B)
    (H : sequentialProduct A ⟶ sequentialProduct B) (n : ℤ)
    [(originalRoosComplex A).HasHomology n] [(originalRoosComplex B).HasHomology n] :
    HomologicalComplex.homologyMap (originalRoosPerturbedMap f H) n =
      HomologicalComplex.homologyMap (originalRoosComplexMap f) n :=
  (originalRoosPerturbedHomotopy f H).homologyMap_eq n

/-- **An actual original identity perturbation is homotopic to the native identity map.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A$ have the preceding data and $H:P(A)\to P(A)$ is arbitrary.
Then $\mathcal R(1_A,H)\simeq1_{\mathcal R(A)}$ by the actual coefficient identity law.

Source: derived here.
-/
def originalRoosIdentityHomotopy {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) :
    Homotopy (originalRoosPerturbedMap (𝟙 A) H) (𝟙 (originalRoosComplex A)) :=
  (originalRoosPerturbedHomotopy (𝟙 A) H).trans
    (Homotopy.ofEq (originalRoosComplexMap_id A))

/-- **Actual finite-degree native homotopy equivalence of an original identity perturbation.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,H$ have the preceding data. The actual native homotopy equivalence has
forward map $\mathcal R(1_A,H)$ and backward map $1_{\mathcal R(A)}$.
It is the native identity equivalence copied along the proved homotopy.

Source: derived here.
-/
def originalRoosIdentityHomotopyEquiv {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) :
    HomotopyEquiv (originalRoosComplex A) (originalRoosComplex A) :=
  (HomotopyEquiv.refl (originalRoosComplex A)).copy (originalRoosIdentityHomotopy H).symm

/-- **The actual original identity perturbation is a native quasi-isomorphism.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,H$ have the preceding data and $C$ has native homology.
The actual map $\mathcal R(1_A,H)$ is a quasi-isomorphism because the supplied
native homotopy equivalence was constructed from the actual homotopy.

Source: derived here.
-/
theorem originalRoosIdentity_quasiIso [CategoryWithHomology C] {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) :
    HomologicalComplex.QuasiIso (originalRoosPerturbedMap (𝟙 A) H) := by
  let e := originalRoosIdentityHomotopyEquiv H
  change HomologicalComplex.QuasiIso e.hom
  infer_instance

/-- **Actual native homotopy equivalence remains so under any additive functor.**
$C$ is preadditive with a zero object and countable products; every named sequence
is a functor $\mathbb N^{\mathrm{op}}\to C$, with its original products and differences.
Here $C,A,H$ have the preceding data, $D$ is preadditive and $F:C\to D$ is additive.
The actual mapped identity perturbation is the forward map of the native mapped
homotopy equivalence, without requiring $F$ to preserve products or homology.

Source: derived here.
-/
def originalRoosIdentityMappedHomotopyEquiv {D : Type*} [Category* D] [Preadditive D]
    (F : C ⥤ D) [F.Additive] {A : ℕᵒᵖ ⥤ C}
    (H : sequentialProduct A ⟶ sequentialProduct A) :
    HomotopyEquiv ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj (originalRoosComplex A)) :=
  F.mapHomotopyEquiv (originalRoosIdentityHomotopyEquiv H)

end CategoryTheory.Limits
