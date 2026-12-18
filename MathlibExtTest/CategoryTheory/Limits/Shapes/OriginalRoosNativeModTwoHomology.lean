/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExtTest.CategoryTheory.Limits.Shapes.OriginalRoosNativeIntegerHomology
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteMatrixModTwoCoefficient
public import Mathlib.CategoryTheory.Limits.Shapes.Kernels

/-!
# A nonzero original native cochain coefficient with zero homology target

The actual mod-two coefficient tower has identity product difference, so
all native cochain homology objects of its original Roos double vanish.
The coefficient map itself is nonzero. It kills the nonzero original
degree-one class and is not a quasi-isomorphism. The actual twice-matrix
cochain perturbation composes with this coefficient to the coefficient itself.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace OriginalRoosNativeModTwoHomology

open CofinalIntegerCokernel (tower)
open CofinalModTwoCoefficientControl (zeroTower reduceTower)

/-- **The original source and target native cochain coefficient.**
Here $A$ is the original integer doubling tower, $B$ is the actual mod-two zero-bonding
tower and $\rho:A\to B$ is the published reduction transformation.
Put $v=\mathcal R(\rho):\mathcal R(A)\to\mathcal R(B)$.

Source: derived here.
-/
def coefficient : originalRoosComplex tower ⟶ originalRoosComplex zeroTower :=
  originalRoosComplexMap reduceTower

/-- **The actual mod-two target has zero native degree-zero homology.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data. The original difference $D_B$ is the native
identity, so $\ker D_B=0$ and the proved chart gives $H^0(\mathcal R(B))=0$.

Source: derived here.
-/
theorem target_homology_zero : IsZero ((originalRoosComplex zeroTower).homology 0) := by
  letI : Mono (sequentialDifference zeroTower) := by
    rw [CofinalModTwoCoefficientControl.zeroTower_difference]
    infer_instance
  exact (isZero_kernel_of_mono (sequentialDifference zeroTower)).of_iso
    (originalRoosHomologyZeroKernel zeroTower)

/-- **The actual mod-two target has zero native degree-one homology.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data. The original difference $D_B$ is the native
identity, so its actual cokernel vanishes and $H^1(\mathcal R(B))=0$.

Source: derived here.
-/
theorem target_homology_one : IsZero ((originalRoosComplex zeroTower).homology 1) := by
  letI : Epi (sequentialDifference zeroTower) := by
    rw [CofinalModTwoCoefficientControl.zeroTower_difference]
    infer_instance
  exact (isZero_sequentialLimOne_of_epi zeroTower).of_iso
    (originalRoosHomologyOneCokernel zeroTower)

/-- **Every other actual native cochain homology object of the target is zero.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data and $n\in\mathbb Z$ with $n\ne0,1$.
The actual term $\mathcal R(B)^n$ is zero, hence its native homology in degree $n$ is zero.

Source: derived here.
-/
theorem target_homology_other (n : ℤ) (hn₀ : n ≠ 0) (hn₁ : n ≠ 1) :
    IsZero ((originalRoosComplex zeroTower).homology n) :=
  ShortComplex.isZero_homology_of_isZero_X₂
    (S := (originalRoosComplex zeroTower).sc n) (originalRoosComplex_isZero zeroTower n hn₀ hn₁)

/-- **The actual native mod-two original Roos complex has zero homology in every degree.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data. For each actual integer degree $n$,
$H^n(\mathcal R(B))=0$, with the original zero-bonding coefficient tower unchanged.

Source: derived here.
-/
theorem target_homology_isZero (n : ℤ) : IsZero ((originalRoosComplex zeroTower).homology n) := by
  by_cases hn₀ : n = 0
  · subst n
    exact target_homology_zero
  · by_cases hn₁ : n = 1
    · subst n
      exact target_homology_one
    · exact target_homology_other n hn₀ hn₁

/-- **The actual original native coefficient has zero map on degree-one homology.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data. Since the actual target object is zero,
$H^1(v)=0:H^1(\mathcal R(A))\to H^1(\mathcal R(B))$.

Source: derived here.
-/
theorem coefficient_homology_one_zero : HomologicalComplex.homologyMap coefficient 1 = 0 :=
  target_homology_one.eq_of_tgt _ _

/-- **The actual native coefficient kills a genuine nonzero original cochain class.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data and $\eta\ne0$ is the proved native
degree-one source class. Then $H^1(v)(\eta)=0$ on the actual chosen homology objects.

Source: derived here.
-/
theorem actual_native_class_loss : OriginalRoosNativeIntegerHomology.nativeClass ≠ 0 ∧
    (HomologicalComplex.homologyMap coefficient 1).hom
      OriginalRoosNativeIntegerHomology.nativeClass = 0 := by
  constructor
  · exact OriginalRoosNativeIntegerHomology.nativeClass_nonzero
  · simp only [coefficient_homology_one_zero, ModuleCat.hom_zero, LinearMap.zero_apply]

/-- **The actual original native coefficient is not a quasi-isomorphism.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v,\eta$ have the preceding data. An actual quasi-isomorphism would identify
the source degree-one homology with the zero target, contradicting $\eta\ne0$.

Source: derived here.
-/
theorem coefficient_not_quasiIso : ¬ HomologicalComplex.QuasiIso coefficient := by
  intro h
  letI := h
  have hs : IsZero ((originalRoosComplex tower).homology 1) :=
    target_homology_one.of_iso (asIso (HomologicalComplex.homologyMap coefficient 1))
  have he := congrArg
    (fun f : (originalRoosComplex tower).homology 1 ⟶ (originalRoosComplex tower).homology 1 =>
      f.hom OriginalRoosNativeIntegerHomology.nativeClass)
    (hs.eq_of_src (𝟙 _) 0)
  apply OriginalRoosNativeIntegerHomology.nativeClass_nonzero
  simpa only [ModuleCat.hom_id, LinearMap.id_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] using he

/-- **The actual original cochain coefficient retains the nonzero product coefficient.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data, with native term Isos $e_0^A,e_0^B$.
Then $(e_0^A)^{-1};v^0;e_0^B=P(\rho)$ on the actual original products.

Source: derived here.
-/
theorem coefficient_original_product : (originalRoosTermZero tower).inv ≫ coefficient.f 0 ≫
    (originalRoosTermZero zeroTower).hom = sequentialProductMap reduceTower := by
  simp only [coefficient, originalRoosComplexMap_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id]

/-- **The actual original native cochain coefficient is nonzero.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data. Its degree-zero component retains the proved
nonzero original product reduction, hence $v\ne0$ as a native cochain map.

Source: derived here.
-/
theorem coefficient_nonzero : coefficient ≠ 0 := by
  intro h
  have e := coefficient_original_product
  rw [h, HomologicalComplex.zero_f_apply, comp_zero, zero_comp] at e
  exact FiniteMatrixModTwoCoefficient.actual_product_reduction_nonzero e.symm

/-- **The actual twice-matrix native source perturbation.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v$ have the preceding data and $H_2=2E_{1,0}$ is the published actual
integer finite matrix. Put $u_2=\mathcal R(1_A,H_2)$ on the original source complex.

Source: derived here.
-/
def sourcePerturbation : originalRoosComplex tower ⟶ originalRoosComplex tower :=
  originalRoosPerturbedMap (𝟙 tower) FiniteMatrixModTwoCoefficient.homotopyTwo

/-- **The actual native finite perturbation composes with reduction to the coefficient itself.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v,H_2,u_2$ have the preceding data. The actual original product squares
give the literal native cochain equality $u_2;v=v$, using the two finite-degree readouts.

Source: derived here.
-/
theorem actual_native_perturbation_coefficient_square : sourcePerturbation ≫ coefficient =
    coefficient := by
  apply HomologicalComplex.from_double_hom_ext
  · change sourcePerturbation.f 0 ≫ coefficient.f 0 = coefficient.f 0
    simp only [sourcePerturbation, coefficient, originalRoosPerturbedMap_zero,
      originalRoosComplexMap_zero, Category.assoc, Iso.inv_hom_id_assoc]
    have h := FiniteMatrixModTwoCoefficient.actual_product_coefficient_square
    dsimp only [originalCoefficientProduct] at h
    simpa only [Category.assoc] using congrArg (fun q =>
      (originalRoosTermZero tower).hom ≫ q ≫ (originalRoosTermZero zeroTower).inv) h
  · change sourcePerturbation.f 1 ≫ coefficient.f 1 = coefficient.f 1
    simp only [sourcePerturbation, coefficient, originalRoosPerturbedMap_one,
      originalRoosComplexMap_one, Category.assoc, Iso.inv_hom_id_assoc]
    have h := FiniteMatrixModTwoCoefficient.actual_defect_coefficient_square
    dsimp only [originalCoefficientDefect] at h
    simpa only [Category.assoc] using congrArg (fun q =>
      (originalRoosTermOne tower).hom ≫ q ≫ (originalRoosTermOne zeroTower).inv) h

/-- **The actual source perturbation is a native quasi-isomorphism.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v,H_2,u_2$ have the preceding data. The actual finite product homotopy
constructs a native homotopy equivalence, hence $u_2$ is a quasi-isomorphism.

Source: derived here.
-/
theorem sourcePerturbation_quasiIso : HomologicalComplex.QuasiIso sourcePerturbation :=
  originalRoosIdentity_quasiIso FiniteMatrixModTwoCoefficient.homotopyTwo

/-- **Actual source homotopy equivalence does not repair the non-quasi-isomorphism coefficient.**
$A$ is the original integer doubling tower, $B$ the mod-two zero-bonding tower,
$\rho:A\to B$ is reduction and $v=\mathcal R(\rho)$ is its actual native cochain map.
Here $A,B,\rho,v,H_2,u_2$ have the preceding data. Although $u_2$ is a native
quasi-isomorphism, $u_2;v=v$ is nonzero and is not a quasi-isomorphism.

Source: derived here.
-/
theorem actual_quasiIso_source_nonzero_coefficient_loss :
    HomologicalComplex.QuasiIso sourcePerturbation ∧ sourcePerturbation ≫ coefficient ≠ 0 ∧
      ¬ HomologicalComplex.QuasiIso (sourcePerturbation ≫ coefficient) := by
  rw [actual_native_perturbation_coefficient_square]
  exact ⟨sourcePerturbation_quasiIso, coefficient_nonzero, coefficient_not_quasiIso⟩

end OriginalRoosNativeModTwoHomology
