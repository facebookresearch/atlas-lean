/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosHomologyNaturality
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteMatrixIntegerPerturbation
public import MathlibExtTest.CategoryTheory.Limits.Shapes.FiniteMatrixConstantIntegerLimit

/-!
# Genuine native original Roos homology and non-surjective quasi-isomorphism components

The original alternating integer cokernel class gives a nonzero element
of the actual native degree-one cochain homology. The finite matrix
perturbation is a native quasi-isomorphism, although both its degree-zero
and degree-one components are non-surjective. The constant integer tower
also gives a nonzero actual native degree-zero homology class.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits Opposite

namespace OriginalRoosNativeIntegerHomology

open CofinalIntegerCokernel (tower pulseClass)

/-- **The actual original native integer cochain complex.**
Here $A$ is the published integer tower with successor bond $2$.
The actual native cochain complex is $K=\mathcal R(A)$ in integer degrees zero and one.

Source: derived here.
-/
def K : CochainComplex (ModuleCat.{0} ℤ) ℤ := originalRoosComplex tower

/-- **The actual original finite-matrix cochain perturbation.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K$ have the preceding data and $H=3E_{1,0}$ is the published actual matrix.
Put $u=\mathcal R(1_A,H):K\to K$.

Source: derived here.
-/
def perturbation : K ⟶ K :=
  originalRoosPerturbedMap (𝟙 tower) FiniteMatrixIntegerPerturbation.homotopy

/-- **The actual native degree-zero component is the original non-surjective product map.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u$ have the preceding data, $e_0:K^0\cong P(A)$ is the native term Iso
and $R$ is the published integer product perturbation. Then $e_0^{-1};u^0;e_0=R$.

Source: derived here.
-/
theorem degree_zero_original_product :
    (originalRoosTermZero tower).inv ≫ perturbation.f 0 ≫
        (originalRoosTermZero tower).hom = FiniteMatrixIntegerPerturbation.productPerturbation := by
  simp only [perturbation, originalRoosPerturbedMap_zero, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id,
    FiniteMatrixIntegerPerturbation.productPerturbation, originalCoefficientProduct]

/-- **The actual native degree-one component is the original non-surjective defect map.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u$ have the preceding data, $e_1:K^1\cong P(A)$ is the native term Iso
and $Q$ is the published integer defect perturbation. Then $e_1^{-1};u^1;e_1=Q$.

Source: derived here.
-/
theorem degree_one_original_defect :
    (originalRoosTermOne tower).inv ≫ perturbation.f 1 ≫
        (originalRoosTermOne tower).hom = FiniteMatrixIntegerPerturbation.defectPerturbation := by
  simp only [perturbation, originalRoosPerturbedMap_one, Category.assoc,
    Iso.inv_hom_id_assoc, Iso.inv_hom_id, Category.id_comp, Category.comp_id,
    FiniteMatrixIntegerPerturbation.defectPerturbation, originalCoefficientDefect]

/-- **The actual native degree-zero cochain component is not surjective.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u,e_0$ have the preceding data. Surjectivity of $u^0$ would give
surjectivity of the published product map $R$ by the actual native term Iso, a contradiction.

Source: derived here.
-/
theorem degree_zero_not_surjective : ¬ Function.Surjective (perturbation.f 0).hom := by
  intro h
  apply FiniteMatrixIntegerPerturbation.productPerturbation_not_surjective
  intro y
  let e := (originalRoosTermZero tower).toLinearEquiv
  obtain ⟨x, hx⟩ := h (e.symm y)
  refine ⟨e x, ?_⟩
  rw [← degree_zero_original_product]
  change e ((perturbation.f 0).hom (e.symm (e x))) = y
  rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]

/-- **The actual native degree-one cochain component is not surjective.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u,e_1$ have the preceding data. Surjectivity of $u^1$ would give
surjectivity of the published defect map $Q$ by the actual native term Iso, a contradiction.

Source: derived here.
-/
theorem degree_one_not_surjective : ¬ Function.Surjective (perturbation.f 1).hom := by
  intro h
  apply FiniteMatrixIntegerPerturbation.defectPerturbation_not_surjective
  intro y
  let e := (originalRoosTermOne tower).toLinearEquiv
  obtain ⟨x, hx⟩ := h (e.symm y)
  refine ⟨e x, ?_⟩
  rw [← degree_one_original_defect]
  change e ((perturbation.f 1).hom (e.symm (e x))) = y
  rw [LinearEquiv.symm_apply_apply, hx, LinearEquiv.apply_symm_apply]

/-- **The actual non-surjective native components form a quasi-isomorphism.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u$ have the preceding data. The map $u$ is a native quasi-isomorphism
because its native product homotopy constructs an actual homotopy equivalence.

Source: derived here.
-/
theorem perturbation_quasiIso : HomologicalComplex.QuasiIso perturbation :=
  originalRoosIdentity_quasiIso FiniteMatrixIntegerPerturbation.homotopy

/-- **The original alternating class gives an actual native degree-one homology class.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K$ have the preceding data, $\xi\ne0$ is the original alternating cokernel class
and $\chi:H^1(K)\cong L^1(A)$ is the proved native chart. Put $\eta=\chi^{-1}(\xi)$.

Source: derived here.
-/
def nativeClass : K.homology 1 :=
  (originalRoosHomologyOneCokernel tower).toLinearEquiv.symm pulseClass

/-- **The actual native cochain class has the original cokernel readout.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,\xi,\eta,\chi$ have the preceding data. Then $\chi(\eta)=\xi$.

Source: derived here.
-/
theorem nativeClass_original_readout :
    (originalRoosHomologyOneCokernel tower).hom.hom nativeClass = pulseClass :=
  (originalRoosHomologyOneCokernel tower).toLinearEquiv.apply_symm_apply pulseClass

/-- **The actual original native degree-one class is nonzero.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,\xi,\eta,\chi$ have the preceding data. Since $\chi$ is an actual native Iso
and the original class $\xi$ is nonzero, $\eta\ne0$ in $H^1(K)$.

Source: derived here.
-/
theorem nativeClass_nonzero : nativeClass ≠ 0 := by
  intro h
  apply CofinalIntegerCokernel.pulseClass_nonzero
  have e := nativeClass_original_readout
  rw [h, map_zero] at e
  exact e.symm

/-- **The actual native quasi-isomorphism preserves every chosen cochain homology map.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u$ have the preceding data and $n\in\mathbb Z$. Then
$H^n(u)=1_{H^n(K)}$ on the actual native homology object.

Source: derived here.
-/
theorem perturbation_homology_identity (n : ℤ) :
    HomologicalComplex.homologyMap perturbation n = 𝟙 (K.homology n) :=
  originalRoosIdentity_homologyMap FiniteMatrixIntegerPerturbation.homotopy n

/-- **The nonzero actual original native class is preserved by the quasi-isomorphism.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u,\eta$ have the preceding data. Then $H^1(u)(\eta)=\eta\ne0$,
despite both displayed native cochain components being non-surjective.

Source: derived here.
-/
theorem native_nonzero_class_preserved :
    (HomologicalComplex.homologyMap perturbation 1).hom nativeClass = nativeClass ∧
      (HomologicalComplex.homologyMap perturbation 1).hom nativeClass ≠ 0 := by
  constructor
  · simpa only [perturbation_homology_identity, ModuleCat.hom_id, LinearMap.id_apply] using
      (rfl : nativeClass = nativeClass)
  · simpa only [perturbation_homology_identity, ModuleCat.hom_id, LinearMap.id_apply] using
      nativeClass_nonzero

/-- **The actual cochain quasi-isomorphism has genuinely non-surjective product components.**
$A$ is the original integer doubling tower, $K=\mathcal R(A)$,
$H=3E_{1,0}$ and $u=\mathcal R(1_A,H)$ are the actual native data.
Here $A,K,H,u,\eta$ have the preceding data. The actual native map is a quasi-isomorphism,
both its nonzero-degree components are non-surjective, and its degree-one homology is nonzero.

Source: derived here.
-/
theorem actual_quasiIso_non_surjective_components_nonzero_homology :
    HomologicalComplex.QuasiIso perturbation ∧
      ¬ Function.Surjective (perturbation.f 0).hom ∧
      ¬ Function.Surjective (perturbation.f 1).hom ∧ nativeClass ≠ 0 :=
  ⟨perturbation_quasiIso, degree_zero_not_surjective, degree_one_not_surjective,
    nativeClass_nonzero⟩

/-- **The actual constant integer limit gives native degree-zero cochain homology.**
Here $A_1$ is the published identity-bonding integer tower and $\ell\ne0$ is its actual
chosen-limit element. Under $\chi_0:H^0(\mathcal R(A_1))\cong\lim A_1$, put
$\eta_0=\chi_0^{-1}(\ell)$ in the actual native cochain homology object.

Source: derived here.
-/
def nativeConstantClass :
    (originalRoosComplex FiniteMatrixConstantIntegerLimit.tower).homology 0 :=
  (originalRoosHomologyZeroLimit FiniteMatrixConstantIntegerLimit.tower).toLinearEquiv.symm
    FiniteMatrixConstantIntegerLimit.diagonal

/-- **The actual degree-zero native class has the original chosen-limit readout.**
$A_1$ is the identity-bonding integer tower, $\ell\in\lim A_1$ is its original
diagonal element, and $\chi_0:H^0(\mathcal R(A_1))\cong\lim A_1$ is the native chart.
Here $A_1,\ell,\eta_0,\chi_0$ have the preceding data. Then $\chi_0(\eta_0)=\ell$.

Source: derived here.
-/
theorem nativeConstantClass_limit_readout :
    (originalRoosHomologyZeroLimit FiniteMatrixConstantIntegerLimit.tower).hom.hom
        nativeConstantClass = FiniteMatrixConstantIntegerLimit.diagonal :=
  (originalRoosHomologyZeroLimit FiniteMatrixConstantIntegerLimit.tower).toLinearEquiv
    .apply_symm_apply FiniteMatrixConstantIntegerLimit.diagonal

/-- **The actual original native degree-zero constant-tower class is nonzero.**
$A_1$ is the identity-bonding integer tower, $\ell\in\lim A_1$ is its original
diagonal element, and $\chi_0:H^0(\mathcal R(A_1))\cong\lim A_1$ is the native chart.
Here $A_1,\ell,\eta_0,\chi_0$ have the preceding data. The original chosen-limit
element is nonzero and the native chart is an actual Iso, hence $\eta_0\ne0$.

Source: derived here.
-/
theorem nativeConstantClass_nonzero : nativeConstantClass ≠ 0 := by
  intro h
  apply FiniteMatrixConstantIntegerLimit.diagonal_nonzero
  have e := nativeConstantClass_limit_readout
  rw [h, map_zero] at e
  exact e.symm

/-- **The actual original finite constant-tower perturbation preserves native degree zero.**
$A_1$ is the identity-bonding integer tower, $\ell\in\lim A_1$ is its original
diagonal element, and $\chi_0:H^0(\mathcal R(A_1))\cong\lim A_1$ is the native chart.
Here $A_1,\ell,\eta_0$ have the preceding data and $H_1=3E_{1,0}$ is the published
constant-tower matrix. The actual map $\mathcal R(1_{A_1},H_1)$ sends $\eta_0$ to itself.

Source: derived here.
-/
theorem nativeConstantClass_preserved :
    (HomologicalComplex.homologyMap
      (originalRoosPerturbedMap (𝟙 FiniteMatrixConstantIntegerLimit.tower)
        FiniteMatrixConstantIntegerLimit.homotopy) 0).hom nativeConstantClass =
      nativeConstantClass := by
  exact congrArg (fun f => f.hom nativeConstantClass)
    (originalRoosIdentity_homologyMap FiniteMatrixConstantIntegerLimit.homotopy 0)

end OriginalRoosNativeIntegerHomology
