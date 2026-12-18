import MathlibExtTest.Algebra.Module.ProjectivePolynomialScalarNativeClassifications
import MathlibExt.Algebra.Homology.ShortComplex.SnakeMiddleSquare
import Mathlib.Algebra.Homology.ShortComplex.Preadditive

/-!
# Actual multiplier naturality of the projective polynomial connecting models

For integers \(c,s\), the original scalar diagram at \(s\) maps to the diagram at
\(cs\) by identity on the source row and multiplication by \(c\) on the target row.
The actual quotient and kernel maps commute with that multiplier. The native
middle-square construction therefore earns a map of the chosen snake inputs.

The chosen maps have actual identity and composition controls, and their original
projective kernel and quotient class maps satisfy the native connecting naturality
square. No naturality equality or comparison isomorphism is supplied as a premise.

Source: original polynomial scalar maps, canonical quotient universality, native
preadditivity and the actual `SnakeInput.mapOfMiddleSquare` construction.
-/

noncomputable section

namespace MathlibExtTest.ProjectivePolynomialScalarConnecting

open CategoryTheory
open PolynomialConnectingNativeZModEight

-- The three native projections preserve addition by their literal component maps.
local instance scalarProjectionOne_additive :
    (ShortComplex.π₁ : ShortComplex (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ).Additive where
  map_add _ _ := rfl

local instance scalarProjectionTwo_additive :
    (ShortComplex.π₂ : ShortComplex (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ).Additive where
  map_add _ _ := rfl

local instance scalarProjectionThree_additive :
    (ShortComplex.π₃ : ShortComplex (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ).Additive where
  map_add _ _ := rfl

/-- The actual first quotient maps obey the literal multiplier law
\(q_{0,cs}=c\,q_{0,s}\). Source: original quotient representatives and scalar associativity. -/
theorem scalarFirstQuotientMap_mul (c s : ℤ) :
    scalarFirstQuotientMap (c * s) = c • scalarFirstQuotientMap s := by
  apply sourceObservation.ker.quot_hom_ext
  intro p
  change targetFirstObservation.ker.mkQ ((c * s) • p) =
    c • targetFirstObservation.ker.mkQ (s • p)
  rw [← smul_smul, map_smul]

/-- The actual second quotient maps obey \(q_{1,cs}=c\,q_{1,s}\).
Source: the actual residue quotient representatives and original scalar associativity. -/
theorem scalarSecondQuotientMap_mul (c s : ℤ) :
    scalarSecondQuotientMap (c * s) = c • scalarSecondQuotientMap s := by
  apply sourceObservation.ker.quot_hom_ext
  intro p
  change targetSecondObservation.ker.mkQ ((c * s) • p) =
    c • targetSecondObservation.ker.mkQ (s • p)
  rw [← smul_smul, map_smul]

/-- The actual comparison-kernel maps obey \(k_{cs}=c\,k_s\).
Source: their original first-quotient subtype readouts and the earned quotient multiplier law. -/
theorem scalarComparisonKernelMap_mul (c s : ℤ) :
    scalarComparisonKernelMap (c * s) = c • scalarComparisonKernelMap s := by
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  exact congrArg (fun f => f x.val) (scalarFirstQuotientMap_mul c s)

/-- The actual native vertical maps obey \(v_{cs}=c\,v_s\) on all three terms.
Source: the original kernel/quotient multiplier laws and native additive projection functors. -/
theorem scalarSnakeInput_vertical_mul (c s : ℤ) :
    (scalarSnakeInput (c * s)).v₁₂ = c • (scalarSnakeInput s).v₁₂ := by
  apply ShortComplex.hom_ext
  · have h : (c • (scalarSnakeInput s).v₁₂).τ₁ =
        c • (scalarSnakeInput s).v₁₂.τ₁ := (ShortComplex.π₁).map_zsmul
    rw [h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact congrArg (fun f => f x.down) (scalarComparisonKernelMap_mul c s)
  · have h : (c • (scalarSnakeInput s).v₁₂).τ₂ =
        c • (scalarSnakeInput s).v₁₂.τ₂ := (ShortComplex.π₂).map_zsmul
    rw [h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact congrArg (fun f => f x.down) (scalarFirstQuotientMap_mul c s)
  · have h : (c • (scalarSnakeInput s).v₁₂).τ₃ =
        c • (scalarSnakeInput s).v₁₂.τ₃ := (ShortComplex.π₃).map_zsmul
    rw [h]
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact congrArg (fun f => f x.down) (scalarSecondQuotientMap_mul c s)

/-- Identity on the original source and multiplier \(c\) on the original target
form the actual middle square from scalar \(s\) to scalar \(cs\).
Source: native preadditive composition and the earned vertical multiplier equation. -/
theorem scalarNativeMiddleSquare (c s : ℤ) :
    (𝟙 (scalarSnakeInput s).L₁) ≫ (scalarSnakeInput (c * s)).v₁₂ =
      (scalarSnakeInput s).v₁₂ ≫ (c • 𝟙 (scalarSnakeInput s).L₂) := by
  rw [Category.id_comp, Preadditive.comp_zsmul, Category.comp_id,
    scalarSnakeInput_vertical_mul]

/-- The actual scalar multiplier map of chosen native snake inputs is earned from
its original middle square. Source: native kernel/cokernel extension of that square. -/
def scalarNativeMap (c s : ℤ) : scalarSnakeInput s ⟶ scalarSnakeInput (c * s) :=
  ShortComplex.SnakeInput.mapOfMiddleSquare (scalarSnakeInput s) (scalarSnakeInput (c * s))
    (𝟙 _) (c • 𝟙 _) (scalarNativeMiddleSquare c s)

/-- The actual multiplier-one map on the scalar-two diagram is native identity.
Source: native middle-map extensionality and the original identity row maps. -/
theorem scalarNativeMap_one_two : scalarNativeMap 1 2 = 𝟙 (scalarSnakeInput 2) := by
  apply ShortComplex.SnakeInput.hom_ext_of_middle
  · rfl
  · simp [scalarNativeMap]

/-- The actual two-step chain \(2\to4\to8\) agrees with the direct multiplier-four
map \(2\to8\). Source: native middle-map extensionality and original scalar composition. -/
theorem scalarNativeMap_two_two_comp_two_four :
    scalarNativeMap 2 2 ≫ scalarNativeMap 2 4 = scalarNativeMap 4 2 := by
  apply ShortComplex.SnakeInput.hom_ext_of_middle
  · simp [scalarNativeMap]
  · simp [scalarNativeMap, Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul]

/-- The earned linear kernel reader of the actual scalar diagram has no chart argument.
Source: the canonical original native kernel-class equivalence in the actual scalar model. -/
abbrev scalarKernelReader (s : ℤ) :=
  LinearMap.coefficientNativeKernelClassEquiv.{0, 0, 0, 0, 0, 0, 0, 0}
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The earned scalar quotient reader retains the actual original connecting quotient.
Source: the original native cokernel-class equivalence in that scalar model. -/
abbrev scalarCokernelReader (s : ℤ) :=
  LinearMap.coefficientNativeCokernelClassEquiv.{0, 0, 0, 0, 0, 0, 0, 0}
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The scalar native connecting value has the actual original projective normalization
\(e_C\delta_s=\Delta_{P,s}e_K\). Source: the canonical projective native square. -/
theorem scalarProjectiveClass_native_square (s : ℤ) :
    (scalarCokernelReader s).toLinearMap.comp (scalarSnakeInput s).δ.hom =
      (scalarProjectiveClass s).comp (scalarKernelReader s).toLinearMap :=
  LinearMap.coefficientNativeProjectiveConnectingReader_native_square
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s)

/-- The actual native multiplier map induces an original kernel-class map through
the two earned kernel readers. Source: its chosen kernel row map and actual reader equivalences. -/
def scalarKernelClassMap (c s : ℤ) : (scalarSecondQuotientMap s).ker →ₗ[ℤ]
    (scalarSecondQuotientMap (c * s)).ker :=
  (scalarKernelReader (c * s)).toLinearMap.comp
    ((scalarNativeMap c s).f₀.τ₃.hom.comp (scalarKernelReader s).symm.toLinearMap)

/-- The actual multiplier map induces the original connecting quotient class map.
Source: its chosen cokernel row map and the earned original quotient readers. -/
def scalarCokernelClassMap (c s : ℤ) :
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker ⧸ (scalarComparisonKernelMap s).range →ₗ[ℤ]
    (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker ⧸
      (scalarComparisonKernelMap (c * s)).range :=
  (scalarCokernelReader (c * s)).toLinearMap.comp
    ((scalarNativeMap c s).f₃.τ₁.hom.comp (scalarCokernelReader s).symm.toLinearMap)

/-- Original canonical projective classes satisfy the actual multiplier naturality
square \(C(c,s)\Delta_{P,s}=\Delta_{P,cs}K(c,s)\).
Source: native connecting naturality for the earned middle-square map and the actual
projective normalizations on both scalar diagrams; no equality is assumed. -/
theorem scalarProjectiveClass_naturality (c s : ℤ) :
    (scalarCokernelClassMap c s).comp (scalarProjectiveClass s) =
      (scalarProjectiveClass (c * s)).comp (scalarKernelClassMap c s) := by
  let f := scalarNativeMap c s
  let eKS := scalarKernelReader s
  let eKT := scalarKernelReader (c * s)
  let eCS := scalarCokernelReader s
  let eCT := scalarCokernelReader (c * s)
  apply LinearMap.ext
  intro x
  have hs : eCS ((scalarSnakeInput s).δ (eKS.symm x)) = scalarProjectiveClass s x := by
    simpa only [eKS.apply_symm_apply] using
      congrArg (fun g => g (eKS.symm x)) (scalarProjectiveClass_native_square s)
  have ht : eCT ((scalarSnakeInput (c * s)).δ (f.f₀.τ₃ (eKS.symm x))) =
      scalarProjectiveClass (c * s) (eKT (f.f₀.τ₃ (eKS.symm x))) :=
    congrArg (fun g => g (f.f₀.τ₃ (eKS.symm x)))
      (scalarProjectiveClass_native_square (c * s))
  have hd : f.f₃.τ₁ ((scalarSnakeInput s).δ (eKS.symm x)) =
      (scalarSnakeInput (c * s)).δ (f.f₀.τ₃ (eKS.symm x)) :=
    congrArg (fun g => g (eKS.symm x)) (ShortComplex.SnakeInput.naturality_δ f)
  change eCT (f.f₃.τ₁ (eCS.symm (scalarProjectiveClass s x))) =
    scalarProjectiveClass (c * s) (eKT (f.f₀.τ₃ (eKS.symm x)))
  rw [← hs, eCS.symm_apply_apply]
  exact (congrArg eCT hd).trans ht

/-- The actual original kernel-class multiplier map retains the source quotient
representative: \(K(c,s)(x).val=x.val\).
Source: the original chosen-kernel inclusion readouts and the earned source identity middle map. -/
theorem scalarKernelClassMap_original_value (c s : ℤ) (x : (scalarSecondQuotientMap s).ker) :
    (scalarKernelClassMap c s x).val = x.val := by
  let f := scalarNativeMap c s
  let y := (scalarKernelReader s).symm x
  have hm := congrArg (fun g => g.τ₃) f.comm₀₁
  have hv := congrArg (fun g => (g y).down) hm
  change ((scalarSnakeInput (c * s)).v₀₁.τ₃ (f.f₀.τ₃ y)).down =
    ((scalarSnakeInput s).v₀₁.τ₃ y).down at hv
  have ht := LinearMap.coefficientNativeKernelClassEquiv_original_inclusion
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient (c * s)) (scalarCoefficient (c * s)) (scalarResidueCoefficient (c * s))
    (scalarFirstSquare (c * s)) (scalarSecondSquare (c * s)) (f.f₀.τ₃ y)
  have hs := LinearMap.coefficientNativeKernelClassEquiv_original_inclusion
    sourceObservation sourceObservation sourceObservation sourceReadoutSquare
    targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
    (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
    (scalarFirstSquare s) (scalarSecondSquare s) y
  exact ht.trans (hv.trans (by simpa only [LinearEquiv.apply_symm_apply] using hs.symm))

/-- The original connecting-quotient multiplier map retains the literal scalar
representative: \(C(c,s)[z]=[cz]\).
Source: the actual target multiplier middle map and earned quotient projection readouts. -/
theorem scalarCokernelClassMap_original_mk (c s : ℤ)
    (z : (LinearMap.coefficientComparisonProjection targetFirstObservation targetSecondObservation
      targetSecondObservation targetReadoutSquare).ker) :
    scalarCokernelClassMap c s ((scalarComparisonKernelMap s).range.mkQ z) =
      (scalarComparisonKernelMap (c * s)).range.mkQ (c • z) := by
  let f := scalarNativeMap c s
  let eCS := scalarCokernelReader s
  let eCT := scalarCokernelReader (c * s)
  have hs : eCS ((scalarSnakeInput s).v₂₃.τ₁ (ULift.up z)) =
      (scalarComparisonKernelMap s).range.mkQ z :=
    LinearMap.coefficientNativeCokernelClassEquiv_original_projection
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient s) (scalarCoefficient s) (scalarResidueCoefficient s)
      (scalarFirstSquare s) (scalarSecondSquare s) z
  have ht : eCT ((scalarSnakeInput (c * s)).v₂₃.τ₁ (ULift.up (c • z))) =
      (scalarComparisonKernelMap (c * s)).range.mkQ (c • z) :=
    LinearMap.coefficientNativeCokernelClassEquiv_original_projection
      sourceObservation sourceObservation sourceObservation sourceReadoutSquare
      targetFirstObservation targetSecondObservation targetSecondObservation targetReadoutSquare
      (scalarCoefficient (c * s)) (scalarCoefficient (c * s)) (scalarResidueCoefficient (c * s))
      (scalarFirstSquare (c * s)) (scalarSecondSquare (c * s)) (c • z)
  have hf₂ : f.f₂.τ₁ = c • 𝟙 (scalarSnakeInput s).L₂.X₁ := by
    simpa using (ShortComplex.π₁ : ShortComplex (ModuleCat.{0} ℤ) ⥤ ModuleCat.{0} ℤ).map_zsmul
      (f := 𝟙 (scalarSnakeInput s).L₂) (r := c)
  have hm := congrArg (fun g => g.τ₁) f.comm₂₃
  have hv := congrArg (fun g => g (ULift.up z)) hm.symm
  change f.f₃.τ₁ ((scalarSnakeInput s).v₂₃.τ₁ (ULift.up z)) =
    (scalarSnakeInput (c * s)).v₂₃.τ₁ (f.f₂.τ₁ (ULift.up z)) at hv
  rw [hf₂] at hv
  change f.f₃.τ₁ ((scalarSnakeInput s).v₂₃.τ₁ (ULift.up z)) =
    (scalarSnakeInput (c * s)).v₂₃.τ₁ (ULift.up (c • z)) at hv
  change eCT (f.f₃.τ₁ (eCS.symm ((scalarComparisonKernelMap s).range.mkQ z))) = _
  rw [← hs, eCS.symm_apply_apply]
  exact (congrArg eCT hv).trans ht

end MathlibExtTest.ProjectivePolynomialScalarConnecting
