/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Homology.HomComplex.SourceClassBlockFaithfulness

/-!
# Actual kernel coordinates of an original all-integer class comparison

For the original homotopy retract arrow and its source coefficients, the
class split charts commute with the actual larger, smaller and kernel-block
class comparisons in every integer degree.

Restrict these same charts to the actual comparison kernels. The inverse
recombines their original class representatives through the original class
split chart. The coefficient ring is the same opposite ring throughout.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits
open CategoryTheory.Limits.WeightedKernel

namespace CochainComplex.HomComplex

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  (K P L K' P' : CochainComplex C ℤ) (n : ℤ)
  {u : (HomotopyCategory.quotient C (.up ℤ)).obj K ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj K'}
  {v : (HomotopyCategory.quotient C (.up ℤ)).obj P ⟶
    (HomotopyCategory.quotient C (.up ℤ)).obj P'}
  (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P))))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} :
    Set (End ((HomotopyCategory.quotient C (.up ℤ)).obj P'))))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)

/-- **The actual full class comparison kernel has its original two kernel coordinates.**
For a class killed by the larger comparison, its original smaller restriction
is killed by the smaller comparison, and its complementary class is killed
by the kernel-block comparison. This follows from the existing class square.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

The actual coordinate map is \( \Phi_n: \ker V_n \to_{A^{ \mathrm{op}}} \ker U_n \times \ker
\kappa_n\), \( \xi \mapsto(R'_n \underline \xi,N'_n \underline \xi)\).

Source: derived here.
-/
def classComparisonKernelCoordinates :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (largerClassComparison K P K' P' L n h ρ σ χ hv).ker →ₗ[Aᵐᵒᵖ]
      ((smallerClassComparison K P K' P' L n h ρ σ χ hv).ker ×
        (classKernelComparison K P L n K' P' h ρ σ χ hv).ker) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let V := largerClassComparison K P K' P' L n h ρ σ χ hv
  let U := smallerClassComparison K P K' P' L n h ρ σ χ hv
  let κ := classKernelComparison K P L n K' P' h ρ σ χ hv
  let small := ((restrictClassCoefficients K' P' L n h.right (σ.comp χ)).comp
      V.ker.subtype).codRestrict U.ker (fun x => by
        change U (restrictClassCoefficients K' P' L n h.right (σ.comp χ) x.val) = 0
        have e := sourceClassSplitEquiv_comparison (K := K) (P := P) (L := L)
          (n := n) (K' := K') (P' := P') (h := h) (ρ' := ρ)
          (σ := σ) (χ := χ) (hv := hv) x.val
        rw [LinearMap.mem_ker.mp x.property, map_zero] at e
        exact congrArg Prod.fst e.symm)
  let block := ((classKernelPart K' P' L n h.right (σ.comp χ)).comp
      V.ker.subtype).codRestrict κ.ker (fun x => by
        change κ (classKernelPart K' P' L n h.right (σ.comp χ) x.val) = 0
        have e := sourceClassSplitEquiv_comparison (K := K) (P := P) (L := L)
          (n := n) (K' := K') (P' := P') (h := h) (ρ' := ρ)
          (σ := σ) (χ := χ) (hv := hv) x.val
        rw [LinearMap.mem_ker.mp x.property, map_zero] at e
        exact congrArg Prod.snd e.symm)
  exact small.prod block

/-- **The original inverse recombines the two actual class comparison kernels.**
Apply the existing inverse class split chart to the original smaller and
kernel-block kernel representatives. The comparison square proves that
its actual larger class comparison is zero.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

The actual inverse map is \( \Psi_n: \ker U_n \times \ker \kappa_n \to_{A^{ \mathrm{op}}} \ker
V_n\), with underlying class \( \underline{ \Psi_n(a,k)}=( \delta'_n)^{-1}( \underline a,
\underline k) \in H_{P'}^n\).

Source: derived here.
-/
def classComparisonKernelRecombine :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ((smallerClassComparison K P K' P' L n h ρ σ χ hv).ker ×
      (classKernelComparison K P L n K' P' h ρ σ χ hv).ker) →ₗ[Aᵐᵒᵖ]
        (largerClassComparison K P K' P' L n h ρ σ χ hv).ker := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let V := largerClassComparison K P K' P' L n h ρ σ χ hv
  let U := smallerClassComparison K P K' P' L n h ρ σ χ hv
  let κ := classKernelComparison K P L n K' P' h ρ σ χ hv
  let D := sourceClassSplitEquiv K' P' L n h.right (σ.comp χ)
  let i := U.ker.subtype.prodMap κ.ker.subtype
  exact (D.symm.toLinearMap.comp i).codRestrict V.ker (fun x => by
    change V (D.symm (x.1.val, x.2.val)) = 0
    apply (sourceClassSplitEquiv K P L n h.left ρ).injective
    rw [map_zero]
    have e := sourceClassSplitEquiv_comparison (K := K) (P := P) (L := L)
      (n := n) (K' := K') (P' := P') (h := h) (ρ' := ρ)
      (σ := σ) (χ := χ) (hv := hv) (D.symm (x.1.val, x.2.val))
    rw [LinearEquiv.apply_symm_apply] at e
    rw [LinearMap.mem_ker.mp x.1.property, LinearMap.mem_ker.mp x.2.property] at e
    exact e)

/-- **The actual full class comparison kernel is the product of its two block kernels.**
Both roundtrips are the existing class split chart roundtrips. The native
linear equivalence retains the actual original classes, source retracts,
integer degree and opposite coefficient structure.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

The constructed equivalence is \( \Phi_n: \ker V_n \cong_{A^{ \mathrm{op}}} \ker U_n \times
\ker \kappa_n\), with the original coordinate map and inverse \( \Psi_n\).

Source: derived here.
-/
def classComparisonKernelEquiv :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    (largerClassComparison K P K' P' L n h ρ σ χ hv).ker ≃ₗ[Aᵐᵒᵖ]
      ((smallerClassComparison K P K' P' L n h ρ σ χ hv).ker ×
        (classKernelComparison K P L n K' P' h ρ σ χ hv).ker) := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  let f := classComparisonKernelCoordinates K P L K' P' n h ρ σ χ hv
  let g := classComparisonKernelRecombine K P L K' P' n h ρ σ χ hv
  let D := sourceClassSplitEquiv K' P' L n h.right (σ.comp χ)
  exact LinearEquiv.ofLinearMap f g
    (by
      apply LinearMap.ext
      intro x
      apply Prod.ext
      · apply Subtype.ext
        change (D (D.symm (x.1.val, x.2.val))).1 = x.1.val
        exact congrArg Prod.fst (D.apply_symm_apply (x.1.val, x.2.val))
      · apply Subtype.ext
        change (D (D.symm (x.1.val, x.2.val))).2 = x.2.val
        exact congrArg Prod.snd (D.apply_symm_apply (x.1.val, x.2.val)))
    (by
      apply LinearMap.ext
      intro x
      apply Subtype.ext
      apply D.injective
      change D (D.symm ((D x.val).1, (D x.val).2)) = D x.val
      exact D.apply_symm_apply (D x.val))

/-- **The actual class kernel equivalence preserves the original smaller restriction.**
Its first underlying class is the original smaller source restriction.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

For \( \xi \in \ker V_n\), the exact first-coordinate class is \( \underline{( \Phi_n
\xi)_1}=R'_n \underline \xi \in H_{K'}^n\).

Source: derived here.
-/
theorem classComparisonKernelEquiv_fst :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ∀ x : (largerClassComparison K P K' P' L n h ρ σ χ hv).ker,
      (classComparisonKernelEquiv K P L K' P' n h ρ σ χ hv x).1.val =
        restrictClassCoefficients K' P' L n h.right (σ.comp χ) x.val := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x
  rfl

/-- **The actual class kernel equivalence preserves the original complementary class.**
Its second underlying class-kernel element is the original complementary
source class, with its original restriction-kernel membership.

Let \(C\) be preadditive with independent object and morphism universes, and let
\(K,P,K',P',L\) be original integer cochain complexes. Fix \(n \in \mathbb Z\) and the native
homotopy quotient \(Q\). Let \(r:QK \hookrightarrow QP\), \(r':QK' \hookrightarrow QP'\),
\(h=(u,v):r \to r'\), rings \(A,B\), and \( \rho, \sigma, \chi\) satisfy \(v \rho(a)= \sigma(
\chi(a))v\) in the actual projector centralizers.

Write \(H_P^n= \operatorname{CohomologyClass}(P,L,n)\), and similarly for \(K,P',K'\). The
original additive charts \( \theta_T:H_T^n \cong \operatorname{Hom}(QT,Q(L[n]))\) define the
actual class restrictions \(R_n,R'_n\), extensions \(E_n,E'_n\), parts \(N_n=1-E_nR_n\), and
split charts \( \delta_n=(R_n,N_n)\). Put \(D_n= \ker R_n\); let \(V_n:H_{P'}^n \to H_P^n\),
\(U_n:H_{K'}^n \to H_K^n\) be the original source comparisons and \( \kappa_n=V_n|_{D'_n}\).
All displayed maps use the original \(A^{ \mathrm{op}}\)-action, with right coefficients
restricted through \( \sigma \chi\).

For the original retract maps \(r=(i,e)\), \(r'=(i',e')\), put \(p=i \circ e\), \(p'=i' \circ
e'\). The maps are \( \rho:A \to \operatorname{Cent}(p)\), \( \sigma:B \to
\operatorname{Cent}(p')\), and \( \chi:A \to B\). The actual restriction and extension are
\(R_n \xi= \theta_K^{-1}( \theta_P \xi \circ i)\) and \(E_na= \theta_P^{-1}( \theta_Ka \circ
e)\); primes give the corresponding original right-hand maps.

For \( \xi \in \ker V_n\), the exact second-coordinate kernel element is \( \underline{(
\Phi_n \xi)_2}=N'_n \underline \xi \in D'_n\).

Source: derived here.
-/
theorem classComparisonKernelEquiv_snd :
    letI := smallerClassCoefficients K P L n h.left ρ
    letI := largerClassCoefficients K P L n h.left ρ
    letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
    letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
    ∀ x : (largerClassComparison K P K' P' L n h ρ σ χ hv).ker,
      (classComparisonKernelEquiv K P L K' P' n h ρ σ χ hv x).2.val =
        classKernelPart K' P' L n h.right (σ.comp χ) x.val := by
  letI := smallerClassCoefficients K P L n h.left ρ
  letI := largerClassCoefficients K P L n h.left ρ
  letI := smallerClassCoefficients K' P' L n h.right (σ.comp χ)
  letI := largerClassCoefficients K' P' L n h.right (σ.comp χ)
  intro x
  rfl

end CochainComplex.HomComplex
