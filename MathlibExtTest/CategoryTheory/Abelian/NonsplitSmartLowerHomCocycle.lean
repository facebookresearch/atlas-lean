/-
Copyright (c) 2026 AutoformBot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: AutoformBot
-/
module

public import MathlibExt.Algebra.Homology.HomologicalComplex.SmartLowerCocycleProjection
public import MathlibExtTest.CategoryTheory.Abelian.NonsplitIntegralHomTensorBoundary
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# A genuine nonsplit Ext class lost by the first smart lower cut

The existing nonsplit integral boundary client gives a nonzero native class
in `Ext¹(cokernel(4),(ZMod 4)²)` and an actual representing cocycle in every
native injective model. The original injective complex has zero positive ordinary
homology. Its first smart lower cut therefore kills this cocycle under actual
postcomposition, although the original native cohomology class was nonzero.
The native Hom-complex homology before the cut is nonzero and after it is zero.

Source: the reviewed nonsplit boundary client, the native injective model and its
`IsLE 0` instance, native quotient representatives and the native ordinary
Hom-complex homology/cohomology equivalence. No quotient factory is duplicated.
-/

@[expose] public section

namespace CategoryTheory.NonsplitSmartLowerHomCocycle

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian
open CochainComplex CochainComplex.HomComplex HomologicalComplex
open NonsplitIntegralHomTensorBoundary

local instance : HasExt.{0} (ModuleCat.{0} ℤ) :=
  hasExt_of_enoughInjectives (ModuleCat.{0} ℤ)

/-- **Actual positive ordinary homology of the chosen injective model is zero.**
For the actual coefficient `T=(ZMod 4)²` in `ModuleCat ℤ` and any native
`R : InjectiveResolution T`,
\[
  H^1(R.\mathrm{cochainComplex})=0.
\]
This is ordinary homology of the resolution complex before applying Hom.

Source: the native injective-model `IsLE 0` instance, with the actual positive degree. -/
lemma injectiveModel_firstHomology_isZero (R : InjectiveResolution T) :
    IsZero (R.cochainComplex.homology (1 : ℤ)) :=
  R.cochainComplex.isZero_of_isLE 0 1 (by omega)

/-- **A native nonzero nonsplit cocycle class is killed by the actual first cut.**
For the original integral sequence `S=(ℤ →₄ ℤ → coker(4))`, coefficient
`T=(ZMod 4)²`, and any actual native `R : InjectiveResolution T`, there exists
\[
  \alpha\in Z^1\operatorname{Hom}(\operatorname{coker}(4)[0],R)
\]
with `[α] ≠ 0` and `α.postcomp (R.cochainComplex.πTruncGE 1) = 0`.
Both the original class and the smart-cut projection are native.

Source: the existing nonzero integral boundary cocycle, native quotient
surjectivity, and the proved smart lower projection lemma. -/
lemma nonzero_native_cocycle_killed_by_first_cut (R : InjectiveResolution T) :
    ∃ α : Cocycle ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        integralSequence.X₃) R.cochainComplex 1,
      CohomologyClass.mk α ≠ 0 ∧ α.postcomp (R.cochainComplex.πTruncGE 1) = 0 := by
  obtain ⟨f, hf, _, hnonzero⟩ := integralBoundaryCocycle_exists R
  let ξ := R.extEquivCohomologyClass (R.extMk f 2 rfl hf)
  obtain ⟨α, hα⟩ := ξ.mk_surjective
  refine ⟨α, ?_, ?_⟩
  · intro hz
    exact hnonzero (hα.symm.trans hz)
  · exact CochainComplex.singleCocycle_postcomp_smartLower_eq_zero
      R.cochainComplex 1 (injectiveModel_firstHomology_isZero R) α

/-- **The native quotient value after the first cut is zero.**
For the same original integral `S`, actual coefficient `T=(ZMod 4)²`, and any
native injective model `R`, there is a native cocycle `α` with
\[
  [\alpha]\ne0,\qquad[\alpha\,\pi_{\ge1}]=0.
\]
The original nonzero class is not replaced by a different resolution or coefficient.

Source: the actual killed cocycle and native `CohomologyClass.mk_zero`. -/
lemma nonzero_native_class_has_zero_first_cut_value (R : InjectiveResolution T) :
    ∃ α : Cocycle ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        integralSequence.X₃) R.cochainComplex 1,
      CohomologyClass.mk α ≠ 0 ∧
        CohomologyClass.mk (α.postcomp (R.cochainComplex.πTruncGE 1)) = 0 := by
  obtain ⟨α, hα, hcut⟩ := nonzero_native_cocycle_killed_by_first_cut R
  refine ⟨α, hα, ?_⟩
  rw [hcut]
  exact CohomologyClass.mk_zero _ _ _

/-- **The native ordinary Hom-complex endpoint is nonzero before the cut.**
For the original integral cokernel object, coefficient `T=(ZMod 4)²`, and any
native injective model `R`, the actual ordinary Hom complex has
\[
  \exists z\in H^1(\operatorname{HomComplex}(\operatorname{coker}(4)[0],R)),
    \quad z\ne0.
\]

Source: the native ordinary-homology/cohomology additive equivalence, applied
to the original nonzero nonsplit class. -/
lemma nativeHomComplex_before_first_cut_nonzero (R : InjectiveResolution T) :
    ∃ z : (HomComplex ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        integralSequence.X₃) R.cochainComplex).homology 1, z ≠ 0 := by
  obtain ⟨α, hα, _⟩ := nonzero_native_cocycle_killed_by_first_cut R
  let e := CohomologyClass.homologyAddEquiv
    ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj integralSequence.X₃)
    R.cochainComplex 1
  refine ⟨e.symm (CohomologyClass.mk α), ?_⟩
  intro hz
  have he : CohomologyClass.mk α = 0 := by
    simpa only [AddEquiv.apply_symm_apply, map_zero] using congrArg e hz
  exact hα he

/-- **The native ordinary Hom-complex endpoint is zero after the cut.**
For the same original integral cokernel, coefficient `T=(ZMod 4)²`, native
injective model `R`, and any actual ordinary homology element `z`,
\[
  z\in H^1(\operatorname{HomComplex}(\operatorname{coker}(4)[0],\tau_{\ge1}R))
    \quad\Longrightarrow\quad z=0.
\]

Source: the native ordinary Hom-complex quotient equivalence and the actual
smart-cut endpoint vanishing, with no Hom exactness assumption. -/
lemma nativeHomComplex_after_first_cut_eq_zero (R : InjectiveResolution T)
    (z : (HomComplex ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
      integralSequence.X₃) (R.cochainComplex.truncGE 1)).homology 1) : z = 0 :=
  CochainComplex.singleHomComplex_homology_smartLower_eq_zero
    R.cochainComplex 1 (injectiveModel_firstHomology_isZero R) z

/-- **No actual Hom-complex comparison across this cut is a first-degree quasi-isomorphism.**
For the original integral cokernel, coefficient `T=(ZMod 4)²`, any native
injective model `R`, and any actual complex morphism `φ` from the uncut native
Hom complex to the cut native Hom complex,
\[
  \neg\operatorname{IsIso}(H^1\varphi).
\]
This includes any canonical Hom postcomposition comparison, without inventing
or supplying a comparison isomorphism as input.

Source: a nonzero ordinary source class, zero ordinary target homology, and
native AddCommGrp monicity/injectivity. -/
lemma any_nativeHomComplex_first_cut_comparison_not_isIso (R : InjectiveResolution T)
    (φ : HomComplex ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        integralSequence.X₃) R.cochainComplex ⟶
      HomComplex ((CochainComplex.singleFunctor (ModuleCat.{0} ℤ) 0).obj
        integralSequence.X₃) (R.cochainComplex.truncGE 1)) :
    ¬ IsIso (homologyMap φ (1 : ℤ)) := by
  intro hφ
  letI := hφ
  obtain ⟨z, hz⟩ := nativeHomComplex_before_first_cut_nonzero R
  have hi := (AddCommGrpCat.mono_iff_injective (homologyMap φ (1 : ℤ))).1
    (by infer_instance)
  have he : homologyMap φ (1 : ℤ) z = homologyMap φ (1 : ℤ) 0 :=
    (nativeHomComplex_after_first_cut_eq_zero R _).trans
      (map_zero (homologyMap φ (1 : ℤ)).hom).symm
  exact hz (hi he)

end CategoryTheory.NonsplitSmartLowerHomCocycle
