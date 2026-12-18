/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.CategoryTheory.Preadditive.SourceRetractKernelTargetNaturality

/-!
# Actual target naturality of original comparison quotients

Every original target morphism \(g:Z\to W\) sends the actual ranges of the
full, smaller and kernel-block comparisons into their corresponding ranges.
Native quotient maps therefore act on the three original cokernels.

The original comparison cokernel equivalence commutes with these actual
quotient maps. All representatives, original source arrows and opposite
coefficient actions are retained by the original target morphism.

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

/-- **Every original target morphism descends through the actual full comparison range.**
A full-range representative \(f\circ v\) maps to \(g\circ f\circ v\),
which lies in the actual full range at \(W\). Use this original representative
with the native quotient map and unchanged opposite coefficient structures.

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

For \(g:Z \to W\), the actual map is \(C_g^V:H_Z/ \operatorname{im}V_Z \to_{A^{
\mathrm{op}}}H_W/ \operatorname{im}V_W\), \([f] \mapsto[g \circ f]\).

Source: derived here.
-/
def fullComparisonCokernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    ((Y ⟶ Z) ⧸ (largerSourceComparison h ρ σ χ hv Z).range) →ₗ[Aᵐᵒᵖ]
      ((Y ⟶ W) ⧸ (largerSourceComparison h ρ σ χ hv W).range) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (largerSourceComparison h ρ σ χ hv Z).range.mapQ
    (largerSourceComparison h ρ σ χ hv W).range (largerSourceTargetMap h.left ρ g)
    (by
      rintro y ⟨z, rfl⟩
      refine ⟨largerSourceTargetMap h.right (σ.comp χ) g z, ?_⟩
      exact (Category.assoc _ _ _).symm)

/-- **Every original target morphism descends through the actual smaller comparison range.**
The original smaller range representative \(f\circ u\) maps to
\(g\circ f\circ u\), giving the actual native smaller quotient map.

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

For \(g:Z \to W\), the actual map is \(C_g^U:M_Z/ \operatorname{im}U_Z \to_{A^{
\mathrm{op}}}M_W/ \operatorname{im}U_W\), \([a] \mapsto[g \circ a]\).

Source: derived here.
-/
def smallerComparisonCokernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    ((X ⟶ Z) ⧸ (smallerSourceComparison h ρ σ χ hv Z).range) →ₗ[Aᵐᵒᵖ]
      ((X ⟶ W) ⧸ (smallerSourceComparison h ρ σ χ hv W).range) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (smallerSourceComparison h ρ σ χ hv Z).range.mapQ
    (smallerSourceComparison h ρ σ χ hv W).range (smallerSourceTargetMap h.left ρ g)
    (by
      rintro y ⟨z, rfl⟩
      refine ⟨smallerSourceTargetMap h.right (σ.comp χ) g z, ?_⟩
      exact (Category.assoc _ _ _).symm)

/-- **Every original target morphism descends through the actual kernel-block range.**
Use the original kernel target maps on both source retracts. For a range
representative \(Kf\), associativity identifies its image with the actual
kernel-block comparison of the postcomposed original kernel element.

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

For \(g:Z \to W\), let \(J_g:D_Z \to D_W\) be the original kernel target map. The actual map
is \(C_g^ \kappa:D_Z/ \operatorname{im} \kappa_Z \to_{A^{ \mathrm{op}}}D_W/ \operatorname{im}
\kappa_W\), \([d] \mapsto[J_gd]\).

Source: derived here.
-/
def kernelBlockCokernelTargetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    ((restrictSourceCoefficients h.left Z ρ).ker ⧸
        (sourceKernelComparison Z h ρ σ χ hv).range) →ₗ[Aᵐᵒᵖ]
      ((restrictSourceCoefficients h.left W ρ).ker ⧸
        (sourceKernelComparison W h ρ σ χ hv).range) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  exact (sourceKernelComparison Z h ρ σ χ hv).range.mapQ
    (sourceKernelComparison W h ρ σ χ hv).range
    (sourceRestrictionKernelTargetMap h.left ρ g)
    (by
      rintro y ⟨z, rfl⟩
      refine ⟨sourceRestrictionKernelTargetMap h.right (σ.comp χ) g z, ?_⟩
      apply Subtype.ext
      change v ≫ (z.val ≫ g) = (v ≫ z.val) ≫ g
      exact (Category.assoc _ _ _).symm)

/-- **The original full quotient target map retains its actual representative.**
The class of \(f\) maps to the original class of \(g\circ f\).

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

For \(g:Z \to W\) and \(f \in H_Z\), the exact value is \(C_g^V[f]=[g \circ f] \in H_W/
\operatorname{im}V_W\).

Source: derived here.
-/
theorem fullComparisonCokernelTargetMap_mk (g : Z ⟶ W) (f : Y ⟶ Z) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    fullComparisonCokernelTargetMap h ρ σ χ hv g (Submodule.Quotient.mk f) =
      Submodule.Quotient.mk (f ≫ g) := rfl

/-- **The original comparison cokernel equivalence commutes with every target morphism.**
Its smaller quotient coordinate uses the actual smaller quotient target map;
its kernel-block quotient coordinate uses the actual kernel quotient target map.
Both come from the original ranges and postcomposition representatives.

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

For \(g:Z \to W\), use the constructed quotient charts \( \mathcal C_T\) and the actual maps
\(C_g^V,C_g^U,C_g^ \kappa\). Their exact naturality is \( \mathcal C_W \circ C_g^V=(C_g^U
\times C_g^ \kappa) \circ \mathcal C_Z\).

Source: derived here.
-/
theorem sourceComparisonCokernelEquiv_targetMap (g : Z ⟶ W) :
    letI := largerSourceCoefficients h.left Z ρ
    letI := smallerSourceCoefficients h.left Z ρ
    letI := largerSourceCoefficients h.right Z (σ.comp χ)
    letI := smallerSourceCoefficients h.right Z (σ.comp χ)
    letI := largerSourceCoefficients h.left W ρ
    letI := smallerSourceCoefficients h.left W ρ
    letI := largerSourceCoefficients h.right W (σ.comp χ)
    letI := smallerSourceCoefficients h.right W (σ.comp χ)
    ∀ x : (Y ⟶ Z) ⧸ (largerSourceComparison h ρ σ χ hv Z).range,
      sourceComparisonCokernelEquiv h ρ σ χ hv W
          (fullComparisonCokernelTargetMap h ρ σ χ hv g x) =
        (smallerComparisonCokernelTargetMap h ρ σ χ hv g
            (sourceComparisonCokernelEquiv h ρ σ χ hv Z x).1,
          kernelBlockCokernelTargetMap h ρ σ χ hv g
            (sourceComparisonCokernelEquiv h ρ σ χ hv Z x).2) := by
  letI := largerSourceCoefficients h.left Z ρ
  letI := smallerSourceCoefficients h.left Z ρ
  letI := largerSourceCoefficients h.right Z (σ.comp χ)
  letI := smallerSourceCoefficients h.right Z (σ.comp χ)
  letI := largerSourceCoefficients h.left W ρ
  letI := smallerSourceCoefficients h.left W ρ
  letI := largerSourceCoefficients h.right W (σ.comp χ)
  letI := smallerSourceCoefficients h.right W (σ.comp χ)
  intro x
  refine Quotient.induction_on x ?_
  intro f
  rw [fullComparisonCokernelTargetMap_mk, sourceComparisonCokernelEquiv_mk,
    sourceComparisonCokernelEquiv_mk]
  apply Prod.ext
  · change Submodule.Quotient.mk (h.left.i ≫ (f ≫ g)) =
      Submodule.Quotient.mk ((h.left.i ≫ f) ≫ g)
    exact congrArg Submodule.Quotient.mk (Category.assoc _ _ _).symm
  · change Submodule.Quotient.mk (sourceKernelPart h.left W ρ (f ≫ g)) =
      Submodule.Quotient.mk
        (sourceRestrictionKernelTargetMap h.left ρ g (sourceKernelPart h.left Z ρ f))
    exact congrArg Submodule.Quotient.mk
      (congrArg (fun t => t f) (sourceKernelPart_targetMap h.left ρ g))

end CategoryTheory.Limits.WeightedKernel
