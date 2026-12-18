/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractTargetMaps

/-!
# Actual target naturality of the original comparison kernel

For an original source retract arrow and \(g:Z\to W\), actual target
postcomposition preserves the kernels of its full, smaller and kernel-block
comparison maps. The original comparison kernel equivalence commutes with
these actual kernel maps, in the original opposite coefficient module category.

All kernel maps are native linear restrictions of the actual
postcomposition square.

Source: derived here.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Limits.WeightedKernel

universe uC vC uA uB

variable {C : Type uC} [Category.{vC} C] [Preadditive C]
  {X Y X' Y' : C} {u : X ⟶ X'} {v : Y ⟶ Y'} (h : RetractArrow u v)
  {A : Type uA} [Ring A] {B : Type uB} [Ring B]
  (ρ : A →+* Subring.centralizer ({retractEndProjector h.left} : Set (End Y)))
  (σ : B →+* Subring.centralizer ({retractEndProjector h.right} : Set (End Y')))
  (χ : A →+* B)
  (hv : ∀ a : A, (ρ a).val.asHom ≫ v = v ≫ (σ (χ a)).val.asHom)
  {Z W : C}

/-- **Every original target morphism preserves the actual full comparison kernel.**
For \(f\circ v=0\), associativity gives \((g\circ f)\circ v=0\).
Restrict the original larger target map using precisely that vanishing.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

Fix the original target morphism \(g:Z \to W\); target postcomposition and its native
restriction/quotient maps use the same source retracts and opposite coefficients.

For \(g:Z \to W\), the actual map is \(I_g^V: \ker V_Z \to_{A^{ \mathrm{op}}} \ker V_W\), with
underlying value \( \underline{I_g^Vx}=g \circ \underline x \in H'_W\).

Source: derived here.
-/
def sourceComparisonKernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    (largerSourceComparison h ρ σ χ hv Z).ker →ₗ[Aᵐᵒᵖ]
      (largerSourceComparison h ρ σ χ hv W).ker := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (largerSourceTargetMap h.right (σ.comp χ) g).restrict (fun f hf => by
    change v ≫ (f ≫ g) = 0
    have hz : v ≫ f = 0 := LinearMap.mem_ker.mp hf
    rw [← Category.assoc, hz, zero_comp])

/-- **Every original target morphism preserves the actual smaller comparison kernel.**
Use the actual smaller target map and the original equality \(f\circ u=0\).
Its postcomposition kernel membership follows by associativity.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

Fix the original target morphism \(g:Z \to W\); target postcomposition and its native
restriction/quotient maps use the same source retracts and opposite coefficients.

For \(g:Z \to W\), the actual map is \(I_g^U: \ker U_Z \to_{A^{ \mathrm{op}}} \ker U_W\), with
underlying value \( \underline{I_g^Ua}=g \circ \underline a \in M'_W\).

Source: derived here.
-/
def smallerComparisonKernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    (smallerSourceComparison h ρ σ χ hv Z).ker →ₗ[Aᵐᵒᵖ]
      (smallerSourceComparison h ρ σ χ hv W).ker := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (smallerSourceTargetMap h.right (σ.comp χ) g).restrict (fun f hf => by
    change u ≫ (f ≫ g) = 0
    have hz : u ≫ f = 0 := LinearMap.mem_ker.mp hf
    rw [← Category.assoc, hz, zero_comp])

/-- **Every original target morphism preserves the actual kernel-block comparison kernel.**
The underlying original kernel element has zero composite with \(v\).
Postcompose that same representative and use its actual zero composite;
the original source restriction kernel membership is already earned.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

Fix the original target morphism \(g:Z \to W\); target postcomposition and its native
restriction/quotient maps use the same source retracts and opposite coefficients.

For \(g:Z \to W\), let \(J'_g:D'_Z \to D'_W\) be the original kernel target map. The actual
map is \(I_g^ \kappa: \ker \kappa_Z \to_{A^{ \mathrm{op}}} \ker \kappa_W\), \( \underline{I_g^
\kappa k}=J'_g \underline k\).

Source: derived here.
-/
def kernelBlockKernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    (sourceKernelComparison Z h ρ σ χ hv).ker →ₗ[Aᵐᵒᵖ]
      (sourceKernelComparison W h ρ σ χ hv).ker := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (sourceRestrictionKernelTargetMap h.right (σ.comp χ) g).restrict (fun f hf => by
    apply Subtype.ext
    change v ≫ (f.val ≫ g) = 0
    have hz : v ≫ f.val = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hf)
    rw [← Category.assoc, hz, zero_comp])

/-- **The actual comparison kernel equivalence commutes with every original target map.**
Its smaller coordinate uses the actual smaller comparison kernel map.
Its kernel-block coordinate uses the actual kernel-block kernel map.
Both are earned restrictions of the original postcomposition square.

Let \(C\) be preadditive with independent object and morphism universes. Fix native retracts
\(r=(i,e):X \hookrightarrow Y\), \(r'=(i',e'):X' \hookrightarrow Y'\) and their original
retract arrow \(h=(u,v)\). Let \(A,B\) be rings, \( \rho:A \to \operatorname{Cent}(i \circ
e)\), \( \sigma:B \to \operatorname{Cent}(i' \circ e')\), and \( \chi:A \to B\), with \(v
\rho(a)= \sigma( \chi(a))v\).

For a target \(T\), write \(H_T= \operatorname{Hom}(Y,T)\), \(M_T= \operatorname{Hom}(X,T)\),
\(R_T(f)=f \circ i\), \(E_T(a)=a \circ e\), \(D_T= \ker R_T\), and \(N_T(f)=f-E_T(R_Tf)\);
primes denote the same data for \(r'\). Let \(V_T=v^*:H'_T \to H_T\), \(U_T=u^*:M'_T \to
M_T\), \( \kappa_T=V_T|_{D'_T}:D'_T \to D_T\), and \( \delta_T(f)=(R_Tf,N_Tf)\). These are the
original \(A^{ \mathrm{op}}\)-linear maps; right coefficients are restricted through \( \sigma
\chi\).

Fix the original target morphism \(g:Z \to W\); target postcomposition and its native
restriction/quotient maps use the same source retracts and opposite coefficients.

For \(g:Z \to W\), use the constructed kernel charts \( \Phi_T\) and actual kernel maps
\(I_g^V,I_g^U,I_g^ \kappa\). Their exact naturality is \( \Phi_W \circ I_g^V=(I_g^U \times
I_g^ \kappa) \circ \Phi_Z\).

Source: derived here.
-/
theorem sourceComparisonKernelEquiv_targetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    ∀ x : (largerSourceComparison h ρ σ χ hv Z).ker,
      sourceComparisonKernelEquiv h ρ σ χ hv W
          (sourceComparisonKernelTargetMap h ρ σ χ hv g x) =
        (smallerComparisonKernelTargetMap h ρ σ χ hv g
            (sourceComparisonKernelEquiv h ρ σ χ hv Z x).1,
          kernelBlockKernelTargetMap h ρ σ χ hv g
            (sourceComparisonKernelEquiv h ρ σ χ hv Z x).2) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  intro x
  apply Prod.ext
  · apply Subtype.ext
    change h.right.i ≫ (x.val ≫ g) = (h.right.i ≫ x.val) ≫ g
    exact (Category.assoc _ _ _).symm
  · apply Subtype.ext
    apply Subtype.ext
    change (x.val ≫ g) - h.right.r ≫ (h.right.i ≫ (x.val ≫ g)) =
      (x.val - h.right.r ≫ (h.right.i ≫ x.val)) ≫ g
    simp only [Preadditive.sub_comp, Category.assoc]

end CategoryTheory.Limits.WeightedKernel
