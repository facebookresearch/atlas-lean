/-
Copyright (c) 2026 toskua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialNativeRoosCofinalBackChoice
public import MathlibExt.CategoryTheory.Limits.Shapes.SequentialOriginalRoosHomologyNaturality

/-!
# Actual native cochain homology readouts and original cofinal cokernel maps

An arbitrary actual native Roos cochain map earns its original cokernel
coefficient from its product components. Native homology map data identifies
that coefficient with the actual degree-one cochain homology map. The
original cofinal forward and back-maps therefore retain the published
difference-cokernel comparison and inverse on their original objects.
-/

@[expose] public noncomputable section

set_option autoImplicit false

open CategoryTheory Opposite
open CategoryTheory.Limits.SequentialSubsequence

universe u v

namespace CategoryTheory.Limits

variable {C : Type u} [Category.{v} C]

section Cokernels

variable [Preadditive C] [HasZeroObject C] [HasCountableProducts C] [HasCokernels C]

/-- **The actual native original subsequence map has its published cokernel readout.**
$C$ is preadditive with a zero object, countable products and cokernels.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C$ has the preceding structure and cokernels, $A$ is an inverse sequence and
$s$ is monotone. Then $L^1(\rho_s)=\lambda_s$ on the original difference cokernels.

Source: derived here.
-/
theorem nativeRoosRestriction_read_cokernel (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadCokernel (nativeRoosRestriction s hs A) = limOneRestriction s hs A := by
  apply (cancel_epi (sequentialLimOneπ A)).1
  rw [originalRoosReadCokernel_projection, nativeRoosRestriction_read_one,
    limOneRestriction_projection]

/-- **The actual native original back-map has its published cokernel inverse readout.**
$C$ is preadditive with a zero object, countable products and cokernels.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data with $n\le s(t(n))$ and cokernels in $C$.
Then $L^1(\beta_{s,t})=\operatorname{back}_{s,t}$ on the actual original quotient objects.

Source: derived here.
-/
theorem nativeRoosBack_read_cokernel (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    originalRoosReadCokernel (nativeRoosBack s t hs ht hT A) =
      cofinalLimOneBack s t hs ht hT A := by
  apply (cancel_epi (sequentialLimOneπ (hs.functor.op ⋙ A))).1
  rw [originalRoosReadCokernel_projection, nativeRoosBack_read_one,
    cofinalDefectBack_projection]

end Cokernels

section Abelian

variable [Abelian C] [HasCountableProducts C]

/-- **Arbitrary actual native Roos cochain maps retain their original cokernel coefficient.**
Here $C$ is abelian with countable products, $A,B$ are inverse sequences and
$\phi:\mathcal R(A)\to\mathcal R(B)$ is an actual native cochain map. Let
$\chi_A:H^1(\mathcal R(A))\cong L^1(A)$ be the proved native original chart.
Then $H^1(\phi);\chi_B=\chi_A;L^1(\phi)$, with $L^1(\phi)$ earned from the native product square.

Source: derived here.
-/
theorem nativeRoosHomologyOne_readout {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    HomologicalComplex.homologyMap φ 1 ≫ (originalRoosHomologyOneCokernel B).hom =
      (originalRoosHomologyOneCokernel A).hom ≫ originalRoosReadCokernel φ := by
  let SA := ShortComplex.mk (sequentialDifference A)
    (0 : sequentialProduct A ⟶ (0 : C)) (by simp)
  let SB := ShortComplex.mk (sequentialDifference B)
    (0 : sequentialProduct B ⟶ (0 : C)) (by simp)
  let ψ : SA ⟶ SB := ShortComplex.homMk (originalRoosReadZero φ) (originalRoosReadOne φ)
    (𝟙 (0 : C)) (originalRoosRead_difference φ).symm (by simp)
  let hA := ShortComplex.LeftHomologyData.ofHasCokernel SA rfl
  let hB := ShortComplex.LeftHomologyData.ofHasCokernel SB rfl
  let γ : ShortComplex.LeftHomologyMapData ψ hA hB :=
    { φK := originalRoosReadOne φ
      φH := originalRoosReadCokernel φ
      commi := by
        change originalRoosReadOne φ ≫ 𝟙 _ = 𝟙 _ ≫ originalRoosReadOne φ
        simp only [Category.comp_id, Category.id_comp]
      commf' := by
        change sequentialDifference A ≫ originalRoosReadOne φ =
          originalRoosReadZero φ ≫ sequentialDifference B
        exact originalRoosRead_difference φ
      commπ := by
        change sequentialLimOneπ A ≫ originalRoosReadCokernel φ =
          originalRoosReadOne φ ≫ sequentialLimOneπ B
        exact originalRoosReadCokernel_projection φ }
  let kφ := (HomologicalComplex.shortComplexFunctor' C (ComplexShape.up ℤ) 0 1 2).map φ
  have he : kφ ≫ (originalRoosCokernelDiagramIso B).hom =
      (originalRoosCokernelDiagramIso A).hom ≫ ψ := by
    apply ShortComplex.hom_ext
    · change φ.f 0 ≫ (originalRoosTermZero B).hom =
        (originalRoosTermZero A).hom ≫ originalRoosReadZero φ
      simp only [originalRoosReadZero, Category.assoc, Iso.hom_inv_id_assoc]
    · change φ.f 1 ≫ (originalRoosTermOne B).hom =
        (originalRoosTermOne A).hom ≫ originalRoosReadOne φ
      simp only [originalRoosReadOne, Category.assoc, Iso.hom_inv_id_assoc]
    · exact (originalRoosComplex_isZero A 2 (by decide) (by decide)).eq_of_src _ _
  have hh := congrArg (fun q => ShortComplex.homologyMap q) he
  simp only [ShortComplex.homologyMap_comp] at hh
  have hi : (ComplexShape.up ℤ).prev (1 : ℤ) = 0 :=
    (ComplexShape.up ℤ).prev_eq' (ComplexShape.up_mk (0 : ℤ) 1 (by norm_num))
  have hk : (ComplexShape.up ℤ).next (1 : ℤ) = 2 :=
    (ComplexShape.up ℤ).next_eq' (ComplexShape.up_mk (1 : ℤ) 2 (by norm_num))
  let cA := (originalRoosComplex A).homologyIsoSc' 0 1 2 hi hk
  let cB := (originalRoosComplex B).homologyIsoSc' 0 1 2 hi hk
  let eA := ShortComplex.homologyMap (originalRoosCokernelDiagramIso A).hom
  let eB := ShortComplex.homologyMap (originalRoosCokernelDiagramIso B).hom
  have hc : HomologicalComplex.homologyMap φ 1 ≫ cB.hom =
      cA.hom ≫ ShortComplex.homologyMap kφ := by
    simpa [HomologicalComplex.homologyFunctorIso', HomologicalComplex.homologyFunctorIso,
      HomologicalComplex.homologyIsoSc', HomologicalComplex.natIsoSc',
      HomologicalComplex.isoSc', Functor.isoWhiskerRight] using
      (HomologicalComplex.homologyFunctorIso' (C := C) (c := ComplexShape.up ℤ)
        (i := (0 : ℤ)) (j := 1) (k := 2) hi hk).hom.naturality φ
  have hg : ShortComplex.homologyMap ψ ≫ hB.homologyIso.hom =
      hA.homologyIso.hom ≫ originalRoosReadCokernel φ := γ.homologyMap_comm
  have result : HomologicalComplex.homologyMap φ 1 ≫ cB.hom ≫ eB ≫ hB.homologyIso.hom =
      cA.hom ≫ eA ≫ hA.homologyIso.hom ≫ originalRoosReadCokernel φ := by
    calc
      _ = cA.hom ≫ ShortComplex.homologyMap kφ ≫ eB ≫ hB.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => q ≫ eB ≫ hB.homologyIso.hom) hc
      _ = cA.hom ≫ eA ≫ ShortComplex.homologyMap ψ ≫ hB.homologyIso.hom := by
        simpa only [Category.assoc] using
          congrArg (fun q => cA.hom ≫ q ≫ hB.homologyIso.hom) hh
      _ = _ := by
        simpa only [Category.assoc] using congrArg (fun q => cA.hom ≫ eA ≫ q) hg
  simpa only [originalRoosHomologyOneCokernel, Iso.trans_hom, Category.assoc] using result

/-- **Actual native cochain classes are natural for arbitrary native Roos maps.**
$C$ is abelian with countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,B,\phi,\chi_A,\chi_B$ have the preceding data and
$q_A=\pi_A;\chi_A^{-1}$. Then $q_A;H^1(\phi)=Q_\phi;q_B$ on the actual native objects.

Source: derived here.
-/
theorem nativeRoosCochainClass_readout {A B : ℕᵒᵖ ⥤ C}
    (φ : originalRoosComplex A ⟶ originalRoosComplex B) :
    originalRoosCochainClass A ≫ HomologicalComplex.homologyMap φ 1 =
      originalRoosReadOne φ ≫ originalRoosCochainClass B := by
  apply (cancel_mono (originalRoosHomologyOneCokernel B).hom).1
  simp only [Category.assoc, nativeRoosHomologyOne_readout,
    originalRoosCochainClass_projection_assoc, originalRoosCochainClass_projection,
    originalRoosReadCokernel_projection]

/-- **Actual native degree-one cofinal comparison retains the original finite-defect quotient map.**
Here $C$ is abelian with countable products, $A$ is an inverse sequence and $s$ is monotone.
Then $H^1(\rho_s);\chi_{s^*A}=\chi_A;\lambda_s$ on the actual original homology and cokernels.

Source: derived here.
-/
theorem nativeRoosCofinalHomologyOne_forward (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.homologyMap (nativeRoosRestriction s hs A) 1 ≫
        (originalRoosHomologyOneCokernel (hs.functor.op ⋙ A)).hom =
      (originalRoosHomologyOneCokernel A).hom ≫ limOneRestriction s hs A := by
  rw [nativeRoosHomologyOne_readout, nativeRoosRestriction_read_cokernel]

/-- **Actual native degree-one cofinal back-map retains the original cokernel inverse map.**
$C$ is abelian with countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s,t$ have the preceding data and $n\le s(t(n))$.
Then $H^1(\beta_{s,t});\chi_A=\chi_{s^*A};\operatorname{back}_{s,t}$.

Source: derived here.
-/
theorem nativeRoosCofinalHomologyOne_back (s t : ℕ → ℕ) (hs : Monotone s) (ht : Monotone t)
    (hT : ∀ n, n ≤ s (t n)) (A : ℕᵒᵖ ⥤ C) :
    HomologicalComplex.homologyMap (nativeRoosBack s t hs ht hT A) 1 ≫
        (originalRoosHomologyOneCokernel A).hom =
      (originalRoosHomologyOneCokernel (hs.functor.op ⋙ A)).hom ≫
        cofinalLimOneBack s t hs ht hT A := by
  rw [nativeRoosHomologyOne_readout, nativeRoosBack_read_cokernel]

/-- **Actual native cofinal cochain classes have their finite original product readout.**
$C$ is abelian with countable products.
The named inverse sequences are functors $\mathbb N^{\mathrm{op}}\to C$.
Here $C,A,s$ have the preceding data. Then
$q_A;H^1(\rho_s)=Q_s;q_{s^*A}$, with the actual finite defect map in degree one.

Source: derived here.
-/
theorem nativeRoosCofinalClass_forward (s : ℕ → ℕ) (hs : Monotone s) (A : ℕᵒᵖ ⥤ C) :
    originalRoosCochainClass A ≫ HomologicalComplex.homologyMap (nativeRoosRestriction s hs A) 1 =
      defectRestriction s hs A ≫ originalRoosCochainClass (hs.functor.op ⋙ A) := by
  rw [nativeRoosCochainClass_readout, nativeRoosRestriction_read_one]

end Abelian

end CategoryTheory.Limits
