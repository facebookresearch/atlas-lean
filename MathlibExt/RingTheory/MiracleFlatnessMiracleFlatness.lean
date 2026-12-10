/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Portions of this file are adapted from:

`StacksFrontier/RingTheory/Flat/MiracleFlatness.lean` (AxiomMath/Stacks, revision
c496df0d9beea9deaeabcea8492605f9a0a2313b), for the statement of local miracle flatness:
Licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
Modifications: the Cohen–Macaulay condition `Module.IsMaximalCohenMacaulay S S` is expressed
as the equality of Mathlib's `IsLocalRing.depth` and `ringKrullDim`.
-/

/-
Portions of the private flatness criterion and its tensor and Tor support are adapted from
`StacksFrontier/RingTheory/Flat/LocalCriteria/SquareZeroTor.lean`,
`StacksFrontier/RingTheory/Flat/LocalCriterionVariant/TorVanishing.lean`, and
`StacksFrontier/RingTheory/Flat/LocalCriterionVariant/Criterion.lean`.
The induction on regular parameters is adapted from
`StacksFrontier/RingTheory/Flat/MiracleFlatness.lean`.
All four files are from AxiomMath/Stacks, revision c496df0d9beea9deaeabcea8492605f9a0a2313b,
licensed under the Apache License, Version 2.0 (https://www.apache.org/licenses/LICENSE-2.0).
The cited source files do not specify individual authors or a copyright holder.
The adapted proofs use private helpers and Mathlib's Ext-based depth; the principal-ideal tensor
injectivity lemma is imported from its existing ATLAS module.
-/

module

public import Mathlib.RingTheory.Depth.Basic
public import Mathlib.RingTheory.Flat.Basic
public import Mathlib.RingTheory.LocalRing.RingHom.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.Flat.Tensor
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.Quotient.Noetherian
import Mathlib.RingTheory.Ideal.Quotient.Operations
import Mathlib.RingTheory.KrullDimension.Zero
import MathlibExt.RingTheory.Depth.CohenMacaulaySystemOfParameters
import MathlibExt.RingTheory.MiracleFlatness

/-!
# Local miracle flatness

A local homomorphism from a regular local ring `R` to a Cohen–Macaulay Noetherian local ring
`S` is flat if `dim S = dim R + dim (S/𝔪_R S)`, with the closed fiber formed using the same
algebra map. Cohen–Macaulayness is expressed by Mathlib's Ext-based depth of `S` over itself.

A minimal generating list of `𝔪_R` has length `dim R`. Extend its image in `S` to a system of
parameters using a system of parameters of the closed fiber. The existing theorem on systems of
parameters in Cohen–Macaulay rings makes the extended list regular, so its prefix, the image of
the minimal generating list of `𝔪_R`, is a regular sequence on `S`. Induction on the length of
that generating list in `R`, passing to `R ⧸ (x)` and `S ⧸ x S` at each step, then uses
principal-ideal tensor injectivity and the local flatness criterion. The latter is proved by
Tor-vanishing for quotients killed by powers of an ideal, Artin–Rees and Krull intersection.

## References

* The Stacks Project, Algebra, Lemma 00R4 (miracle flatness).
  https://stacks.math.columbia.edu/tag/00R4
* The public `AxiomMath/Stacks` interface and its precise revision are
  credited in the adaptation notice above.
-/

@[expose] public section

universe u v w x

open TensorProduct IsLocalRing RingTheory.Sequence

namespace MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness

private lemma factB_Jkilled_aux
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    {A : Type*} [AddCommGroup A] [Module S A] {B : Type*} [AddCommGroup B] [Module S B]
    (hA : J • (⊤ : Submodule S A) = ⊥) (hB : J • (⊤ : Submodule S B) = ⊥)
    (f : A →ₗ[S] B) (hf : Function.Injective f) :
    Function.Injective (f.lTensor N) := by
  have hsurj : Function.Surjective (algebraMap S (S ⧸ J)) := Ideal.Quotient.mk_surjective
  set NB := N ⧸ J • (⊤ : Submodule S N) with hNB
  let fbar : (A ⧸ J • (⊤ : Submodule S A)) →ₗ[S] (B ⧸ J • (⊤ : Submodule S B)) :=
    Submodule.mapQ _ _ f (by rw [hA]; exact bot_le)
  let f' : (A ⧸ J • (⊤ : Submodule S A)) →ₗ[S ⧸ J] (B ⧸ J • (⊤ : Submodule S B)) :=
    LinearMap.extendScalarsOfSurjective hsurj fbar
  let qt' : (S ⧸ J) ⊗[S] N ≃ₗ[S ⧸ J] NB :=
    LinearEquiv.extendScalarsOfSurjective hsurj (TensorProduct.quotTensorEquivQuotSMul N J)
  let ΦA : (A ⊗[S] N) ≃ₗ[S] ((A ⧸ J • (⊤ : Submodule S A)) ⊗[S ⧸ J] NB) :=
    (TensorProduct.congr (Submodule.quotEquivOfEqBot _ hA).symm (LinearEquiv.refl S N)).trans
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ J) (S ⧸ J)
        (A ⧸ J • (⊤ : Submodule S A)) N).restrictScalars S).symm.trans
        ((TensorProduct.congr (LinearEquiv.refl (S ⧸ J) _) qt').restrictScalars S))
  let ΦB : (B ⊗[S] N) ≃ₗ[S] ((B ⧸ J • (⊤ : Submodule S B)) ⊗[S ⧸ J] NB) :=
    (TensorProduct.congr (Submodule.quotEquivOfEqBot _ hB).symm (LinearEquiv.refl S N)).trans
      (((TensorProduct.AlgebraTensorModule.cancelBaseChange S (S ⧸ J) (S ⧸ J)
        (B ⧸ J • (⊤ : Submodule S B)) N).restrictScalars S).symm.trans
        ((TensorProduct.congr (LinearEquiv.refl (S ⧸ J) _) qt').restrictScalars S))
  let ΨA : (N ⊗[S] A) ≃ₗ[S] ((A ⧸ J • (⊤ : Submodule S A)) ⊗[S ⧸ J] NB) :=
    (TensorProduct.comm S N A).trans ΦA
  let ΨB : (N ⊗[S] B) ≃ₗ[S] ((B ⧸ J • (⊤ : Submodule S B)) ⊗[S ⧸ J] NB) :=
    (TensorProduct.comm S N B).trans ΦB
  have hf'mk : ∀ a : A, f' (Submodule.Quotient.mk a) = Submodule.Quotient.mk (f a) := by
    intro a
    change fbar (Submodule.Quotient.mk a) = _
    simp only [fbar, Submodule.mapQ_apply]
  have hf'inj : Function.Injective f' := by
    change Function.Injective fbar
    intro x y hxy
    obtain ⟨a, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    obtain ⟨b, rfl⟩ := Submodule.Quotient.mk_surjective _ y
    simp only [fbar, Submodule.mapQ_apply] at hxy
    rw [Submodule.Quotient.eq, hB, Submodule.mem_bot, ← map_sub] at hxy
    rw [Submodule.Quotient.eq, hA, Submodule.mem_bot, sub_eq_zero]
    exact sub_eq_zero.mp (hf (hxy.trans (map_zero f).symm))
  have hlt : Function.Injective ((f'.rTensor NB)) :=
    Module.Flat.rTensor_preserves_injective_linearMap (M := NB) f' hf'inj
  have hsquare : (ΨB.toLinearMap) ∘ₗ (f.lTensor N) =
      ((f'.rTensor NB).restrictScalars S) ∘ₗ (ΨA.toLinearMap) := by
    apply TensorProduct.ext'
    intro n a
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.lTensor_tmul,
      LinearEquiv.coe_coe, LinearMap.restrictScalars_apply, ΨA, ΨB, ΦA, ΦB,
      LinearEquiv.trans_apply, TensorProduct.comm_tmul, TensorProduct.congr_tmul,
      LinearEquiv.refl_apply, LinearEquiv.restrictScalars_apply,
      LinearEquiv.restrictScalars_symm_apply,
      TensorProduct.AlgebraTensorModule.cancelBaseChange_symm_tmul,
      LinearMap.rTensor_tmul]
    rw [show ((J • (⊤ : Submodule S A)).quotEquivOfEqBot hA).symm a
          = Submodule.Quotient.mk a from rfl,
        show ((J • (⊤ : Submodule S B)).quotEquivOfEqBot hB).symm (f a)
          = Submodule.Quotient.mk (f a) from rfl,
        hf'mk a]
  have hcomp : Function.Injective ((ΨB.toLinearMap) ∘ₗ (f.lTensor N)) := by
    rw [hsquare, LinearMap.coe_comp]
    exact hlt.comp ΨA.injective
  intro x y hxy
  apply hcomp
  simp only [LinearMap.coe_comp, Function.comp_apply, hxy]

private lemma smul_top_eq_bot_of_injective {S : Type*} [CommRing S] {J : Ideal S}
    {A B : Type*} [AddCommGroup A] [Module S A] [AddCommGroup B] [Module S B]
    (f : A →ₗ[S] B) (hf : Function.Injective f) (h : J • LinearMap.range f = ⊥) :
    J • (⊤ : Submodule S A) = ⊥ := by
  rw [eq_bot_iff]
  intro x hx
  have hfx : f x ∈ (J • (⊤ : Submodule S A)).map f := Submodule.mem_map_of_mem hx
  rw [Submodule.map_smul'', Submodule.map_top, h, Submodule.mem_bot] at hfx
  exact hf (by simpa using hfx)

private lemma finsupp_mem_smul_top {S : Type*} [CommRing S] {J : Ideal S} {Q : Type*}
    (f : Q →₀ S) (hf : ∀ q, f q ∈ J) : f ∈ J • (⊤ : Submodule S (Q →₀ S)) := by
  classical
  rw [← Finsupp.sum_single f]
  refine Submodule.sum_mem _ fun q _ => ?_
  rw [← mul_one (f q), ← smul_eq_mul, ← Finsupp.smul_single]
  exact Submodule.smul_mem_smul (hf q) Submodule.mem_top

private lemma step2_Jkilled_lTensor_subtype
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    {P : Type w} [AddCommGroup P] [Module S P]
    (hP : J • (⊤ : Submodule S P) = ⊥) (K : Submodule S P) :
    Function.Injective ((K.subtype).lTensor N) := by
  have hK : J • (⊤ : Submodule S K) = ⊥ :=
    smul_top_eq_bot_of_injective K.subtype K.subtype_injective
      (by rw [eq_bot_iff, ← hP]; exact Submodule.smul_mono le_rfl le_top)
  exact factB_Jkilled_aux J hquot hK hP K.subtype K.subtype_injective

private theorem lemmaC_reduction_tor {R : Type*} [CommRing R]
    {M : Type*} [AddCommGroup M] [Module R M]
    {N : Type*} {P : Type*} [AddCommGroup N] [AddCommGroup P] [Module R N] [Module R P]
    (f : N →ₗ[R] P) (hf : Function.Surjective f)
    (g : M →ₗ[R] N) (hg : Function.Injective g) (H : Function.Exact g f)
    (A : Type*) [AddCommGroup A] [Module R A]
    (hTor : Function.Injective
      (LinearMap.rTensor P (LinearMap.ker (Finsupp.linearCombination R (id : A → A))).subtype)) :
    Function.Injective (LinearMap.lTensor A g) := by
  classical
  let Q := A →₀ R
  let π : Q →ₗ[R] A := Finsupp.linearCombination R id
  let K := LinearMap.ker π
  have hπ : Function.Surjective π := Finsupp.linearCombination_id_surjective R A
  have hs1 : LinearMap.lTensor Q g ∘ₗ LinearMap.rTensor M K.subtype =
      LinearMap.rTensor N K.subtype ∘ₗ LinearMap.lTensor K g := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have hs2 : LinearMap.lTensor Q f ∘ₗ LinearMap.rTensor N K.subtype =
      LinearMap.rTensor P K.subtype ∘ₗ LinearMap.lTensor K f := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have hs3 : LinearMap.lTensor A g ∘ₗ LinearMap.rTensor M π =
      LinearMap.rTensor N π ∘ₗ LinearMap.lTensor Q g := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  apply LinearMap.ker_eq_bot.mp
  rw [eq_bot_iff]
  intro z hz
  change z ∈ (⊥ : Submodule R _)
  change z = 0
  obtain ⟨y, rfl⟩ := LinearMap.rTensor_surjective M hπ z
  have hy : LinearMap.rTensor N π (LinearMap.lTensor Q g y) = 0 := by
    rw [← LinearMap.comp_apply, ← hs3]
    exact hz
  have hex : Function.Exact K.subtype π := LinearMap.exact_subtype_ker_map π
  obtain ⟨t, ht⟩ := (rTensor_exact (R := R) (M := K) (N := Q) (P := A)
    (f := K.subtype) (g := π) N hex hπ _).mp hy
  have ht0 : LinearMap.lTensor K f t = 0 := by
    apply hTor
    rw [map_zero, ← LinearMap.comp_apply, ← hs2, LinearMap.comp_apply, ht,
      ← LinearMap.comp_apply, ← LinearMap.lTensor_comp,
      H.linearMap_comp_eq_zero, LinearMap.lTensor_zero, LinearMap.zero_apply]
  obtain ⟨u, hu⟩ := (lTensor_exact K H hf t).mp ht0
  have heq : LinearMap.rTensor M K.subtype u = y := by
    apply Module.Flat.lTensor_preserves_injective_linearMap g hg
    rw [← LinearMap.comp_apply, hs1, LinearMap.comp_apply, hu, ht]
  rw [← heq, ← LinearMap.comp_apply, ← LinearMap.rTensor_comp]
  have hc : π ∘ₗ K.subtype = 0 := LinearMap.comp_ker_subtype π
  rw [hc, LinearMap.rTensor_zero, LinearMap.zero_apply]

private theorem tor_smul_top_free_rTensor_inj
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    (J : Ideal S)
    (htor : Function.Injective
      (TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype)))
    {Q : Type w} [AddCommGroup Q] [Module S Q] :
    Function.Injective
      (LinearMap.rTensor N (J • (⊤ : Submodule S (Q →₀ S))).subtype) := by
  classical
  have hJsub : Function.Injective (LinearMap.rTensor N J.subtype) := by
    have heq : (TensorProduct.lid S N).toLinearMap.comp (LinearMap.rTensor N J.subtype)
        = TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype) :=
      TensorProduct.ext' fun j n => by simp
    intro x y hxy
    apply (show Function.Injective
        ((TensorProduct.lid S N).toLinearMap.comp (LinearMap.rTensor N J.subtype)) by
      rwa [heq])
    simp only [LinearMap.coe_comp, Function.comp_apply, hxy]
  set up : (Q →₀ J) →ₗ[S] (Q →₀ S) := Finsupp.mapRange.linearMap (J.subtype) with hup
  have hrange : LinearMap.range up = J • (⊤ : Submodule S (Q →₀ S)) := by
    apply le_antisymm
    · rintro _ ⟨f, rfl⟩
      refine finsupp_mem_smul_top _ fun q => ?_
      simp only [hup, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
      exact (f q).property
    · rw [Submodule.smul_le]
      intro s hs x _
      refine ⟨Finsupp.mapRange (fun t => ⟨s * t, J.mul_mem_right _ hs⟩) (by ext; simp) x, ?_⟩
      ext q
      simp [hup, Finsupp.mapRange.linearMap_apply, Finsupp.mapRange_apply]
  have hupinj : Function.Injective up :=
    Finsupp.mapRange_injective _ (by simp) (Submodule.subtype_injective J)
  let φ : (Q →₀ J) ≃ₗ[S] ↥(J • (⊤ : Submodule S (Q →₀ S))) :=
    (LinearEquiv.ofInjective up hupinj).trans (LinearEquiv.ofEq _ _ hrange)
  have hfactor : (J • (⊤ : Submodule S (Q →₀ S))).subtype.comp (φ : (Q →₀ J) →ₗ[S] _) = up :=
    rfl
  have hsubeq : (J • (⊤ : Submodule S (Q →₀ S))).subtype
      = up.comp (φ.symm : ↥(J • (⊤ : Submodule S (Q →₀ S))) →ₗ[S] (Q →₀ J)) := by
    rw [← hfactor]
    ext x
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearEquiv.apply_symm_apply]
  suffices h : Function.Injective (LinearMap.rTensor N up) by
    rw [hsubeq, LinearMap.rTensor_comp]
    exact h.comp (LinearEquiv.rTensor N φ.symm).injective
  set μ : (J ⊗[S] N) →ₗ[S] N :=
    (TensorProduct.lid S N).toLinearMap.comp (LinearMap.rTensor N J.subtype) with hμ
  have hμinj : Function.Injective μ := (TensorProduct.lid S N).injective.comp hJsub
  set e1 := TensorProduct.finsuppLeft S S J N Q with he1
  set e2 := TensorProduct.finsuppScalarLeft S N Q with he2
  have hsquare : e2.toLinearMap.comp (LinearMap.rTensor N up)
      = (Finsupp.mapRange.linearMap μ).comp e1.toLinearMap := by
    apply TensorProduct.ext'
    intro f n
    ext q
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      LinearMap.rTensor_tmul, hup, Finsupp.mapRange.linearMap_apply]
    rw [Finsupp.mapRange_apply, he2, TensorProduct.finsuppScalarLeft_apply_tmul_apply,
      Finsupp.mapRange_apply, he1, TensorProduct.finsuppLeft_apply_tmul_apply, hμ]
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearMap.rTensor_tmul,
      LinearEquiv.coe_coe, TensorProduct.lid_tmul, Submodule.coe_subtype]
  have hRHSinj : Function.Injective ((Finsupp.mapRange.linearMap μ).comp e1.toLinearMap) :=
    (Finsupp.mapRange_injective _ (by simp) hμinj).comp e1.injective
  rw [← hsquare] at hRHSinj
  exact (LinearMap.coe_comp e2.toLinearMap (LinearMap.rTensor N up) ▸ hRHSinj).of_comp

private theorem ladder_chase
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    {KM PM FM K'M DM : Type*}
    [AddCommGroup KM] [Module S KM] [AddCommGroup PM] [Module S PM]
    [AddCommGroup FM] [Module S FM] [AddCommGroup K'M] [Module S K'M]
    [AddCommGroup DM] [Module S DM]
    (ιK : KM →ₗ[S] PM) (φ : PM →ₗ[S] FM) (ψ : KM →ₗ[S] FM)
    (ιK' : K'M →ₗ[S] FM) (φK : KM →ₗ[S] K'M) (jD : DM →ₗ[S] KM) (lJ : DM →ₗ[S] PM)
    (hψ1 : ψ = φ.comp ιK) (hψ2 : ψ = ιK'.comp φK)
    (hιK'rT : Function.Injective (LinearMap.rTensor N ιK'))
    (hexact : Function.Exact jD φK) (hφKsurj : Function.Surjective φK)
    (hlJ : lJ = ιK.comp jD)
    (hlJrT : Function.Injective (LinearMap.rTensor N lJ)) :
    Function.Injective (LinearMap.rTensor N ιK) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  have hψx : LinearMap.rTensor N ψ x = 0 := by
    rw [hψ1, LinearMap.rTensor_comp, LinearMap.comp_apply, hx, map_zero]
  have hφKx : LinearMap.rTensor N φK x = 0 := by
    rw [hψ2, LinearMap.rTensor_comp, LinearMap.comp_apply] at hψx
    exact hιK'rT (by rw [hψx, map_zero])
  obtain ⟨z, hz⟩ := (rTensor_exact N hexact hφKsurj x).mp hφKx
  have hlJz : LinearMap.rTensor N lJ z = 0 := by
    rw [hlJ, LinearMap.rTensor_comp, LinearMap.comp_apply, hz, hx]
  have hz0 : z = 0 := hlJrT (by rw [hlJz, map_zero])
  rw [← hz, hz0, map_zero]

private theorem finsupp_ker_quotient
    {S Q : Type*} [CommRing S] (J : Ideal S) :
    LinearMap.ker (Finsupp.mapRange.linearMap (Submodule.mkQ J) :
      (Q →₀ S) →ₗ[S] (Q →₀ (S ⧸ J))) = J • (⊤ : Submodule S (Q →₀ S)) := by
  rw [Finsupp.ker_mapRange]
  simp only [Submodule.ker_mkQ]
  apply le_antisymm
  · intro f hf
    rw [Finsupp.mem_submodule_iff] at hf
    exact finsupp_mem_smul_top f hf
  · rw [Submodule.smul_le]
    intro s hs x _
    rw [Finsupp.mem_submodule_iff]
    intro q
    rw [Finsupp.smul_apply, smul_eq_mul]
    exact J.mul_mem_right _ hs

private theorem finsupp_quotient_annihilated
    {S Q : Type*} [CommRing S] (J : Ideal S) :
    J • (⊤ : Submodule S (Q →₀ (S ⧸ J))) = ⊥ := by
  rw [eq_bot_iff, Submodule.smul_le]
  intro s hs x _
  rw [Submodule.mem_bot]
  ext q
  rw [Finsupp.smul_apply, Finsupp.coe_zero, Pi.zero_apply, Algebra.smul_def,
    Ideal.Quotient.algebraMap_eq, Ideal.Quotient.eq_zero_iff_mem.mpr hs, zero_mul]

private theorem submodule_rTensor_injective_of_quotient
    {S N P F : Type*} [CommRing S] [AddCommGroup N] [Module S N]
    [AddCommGroup P] [Module S P] [AddCommGroup F] [Module S F]
    (J : Ideal S) (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    (φ : P →ₗ[S] F) (K : Submodule S P) (hsub : LinearMap.ker φ ≤ K)
    (hF : J • (⊤ : Submodule S F) = ⊥)
    (hbase : Function.Injective (LinearMap.rTensor N (LinearMap.ker φ).subtype)) :
    Function.Injective (LinearMap.rTensor N K.subtype) := by
  let ψ : K →ₗ[S] F := φ.comp K.subtype
  let K' := LinearMap.range ψ
  let φK : K →ₗ[S] K' := ψ.rangeRestrict
  let D := Submodule.comap K.subtype (LinearMap.ker φ)
  have hker : LinearMap.ker φK = D := by
    rw [LinearMap.ker_rangeRestrict, LinearMap.ker_comp]
  have hexact : Function.Exact D.subtype φK := by
    rw [LinearMap.exact_iff, hker, Submodule.range_subtype]
  let e : D ≃ₗ[S] LinearMap.ker φ := Submodule.comapSubtypeEquivOfLe hsub
  have hcompose : (LinearMap.ker φ).subtype.comp (e : D →ₗ[S] LinearMap.ker φ) =
      K.subtype.comp D.subtype := by
    ext d
    rfl
  have hιK' : Function.Injective (LinearMap.rTensor N K'.subtype) := by
    rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
    exact step2_Jkilled_lTensor_subtype J hquot hF K'
  have hlJ : Function.Injective (LinearMap.rTensor N (K.subtype.comp D.subtype)) := by
    rw [← hcompose, LinearMap.rTensor_comp]
    exact hbase.comp (LinearEquiv.rTensor N e).injective
  exact ladder_chase (KM := K) (PM := P) (FM := F) (K'M := K') (DM := D)
    K.subtype φ ψ K'.subtype φK D.subtype (K.subtype.comp D.subtype)
    rfl rfl hιK' hexact ψ.surjective_rangeRestrict rfl hlJ

private theorem tor_first_slot_ladder
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    {Q : Type w} [AddCommGroup Q] [Module S Q] (hQ : J • (⊤ : Submodule S Q) = ⊥)
    (hbase : Function.Injective
      (LinearMap.rTensor N (J • (⊤ : Submodule S (Q →₀ S))).subtype)) :
    Function.Injective
      (LinearMap.rTensor N
        (LinearMap.ker (Finsupp.linearCombination S (id : Q → Q))).subtype) := by
  let φ : (Q →₀ S) →ₗ[S] (Q →₀ (S ⧸ J)) := Finsupp.mapRange.linearMap (Submodule.mkQ J)
  apply submodule_rTensor_injective_of_quotient J hquot φ _ ?_
    (finsupp_quotient_annihilated J) ?_
  · rw [finsupp_ker_quotient, Submodule.smul_le]
    intro s hs x _
    rw [LinearMap.mem_ker, ← Submodule.mem_bot S, ← hQ, map_smul]
    exact Submodule.smul_mem_smul hs Submodule.mem_top
  · have hk : LinearMap.ker φ = J • (⊤ : Submodule S (Q →₀ S)) :=
      finsupp_ker_quotient J
    rw [hk]
    exact hbase

private theorem tor_vanishing_Jkilled_first_slot
    {S : Type*} [CommRing S] {N : Type*} [AddCommGroup N] [Module S N]
    (J : Ideal S)
    (hquot : Module.Flat (S ⧸ J) (N ⧸ J • (⊤ : Submodule S N)))
    (htor : Function.Injective
      (TensorProduct.lift ((LinearMap.lsmul S N).comp J.subtype)))
    {Q : Type w} [AddCommGroup Q] [Module S Q] (hQ : J • (⊤ : Submodule S Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor N
        (LinearMap.ker (Finsupp.linearCombination S (id : Q → Q))).subtype) := by
  exact tor_first_slot_ladder J hquot hQ (tor_smul_top_free_rTensor_inj J htor)

private theorem lift_lsmul_injective_of_rTensor_injective {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (htor : Function.Injective (LinearMap.rTensor M I.subtype)) :
    Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)) := by
  have heq :
    (TensorProduct.lid R M).toLinearMap.comp (LinearMap.rTensor M I.subtype) =
      TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype) := by
    apply TensorProduct.ext'; intro j n; simp
  rw [← heq, LinearMap.coe_comp]
  exact (TensorProduct.lid R M).injective.comp htor

private theorem tor2_of_smul_eq_bot {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    {Q : Type x} [AddCommGroup Q] [Module R Q] (hQ : I • (⊤ : Submodule R Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  have hfirst :
    Function.Injective
      (LinearMap.rTensor M (LinearMap.ker (Finsupp.linearCombination R (id : Q → Q))).subtype) :=
    tor_vanishing_Jkilled_first_slot I hquot htor hQ
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  exact
    lemmaC_reduction_tor (Finsupp.linearCombination R (id : M → M))
      (Finsupp.linearCombination_id_surjective R M) _ (Submodule.subtype_injective _)
      (LinearMap.exact_subtype_ker_map (Finsupp.linearCombination R (id : M → M))) Q hfirst

private theorem tor2_of_submodule {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] {Q : Type x} [AddCommGroup Q] [Module R Q] (P : Submodule R Q)
    (hP :
      Function.Injective
        (LinearMap.rTensor ↥P (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype))
    (hQP :
      Function.Injective
        (LinearMap.rTensor (Q ⧸ P)
          (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype)) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  set K : Submodule R (M →₀ R) := LinearMap.ker (Finsupp.linearCombination R (id : M → M)) with hK
  have hsqQ :
    (LinearMap.lTensor (M →₀ R) P.mkQ) ∘ₗ (LinearMap.rTensor Q K.subtype) =
      (LinearMap.rTensor (Q ⧸ P) K.subtype) ∘ₗ (LinearMap.lTensor ↥K P.mkQ) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have hsqP :
    (LinearMap.lTensor (M →₀ R) P.subtype) ∘ₗ (LinearMap.rTensor ↥P K.subtype) =
      (LinearMap.rTensor Q K.subtype) ∘ₗ (LinearMap.lTensor ↥K P.subtype) := by
    rw [LinearMap.lTensor_comp_rTensor, LinearMap.rTensor_comp_lTensor]
  have hFinj : Function.Injective (LinearMap.lTensor (M →₀ R) P.subtype) :=
    Module.Flat.lTensor_preserves_injective_linearMap P.subtype P.subtype_injective
  have hex : Function.Exact (LinearMap.lTensor ↥K P.subtype) (LinearMap.lTensor ↥K P.mkQ) :=
    lTensor_exact ↥K (LinearMap.exact_subtype_mkQ P) P.mkQ_surjective
  have main : ∀ z : ↥K ⊗[R] Q, LinearMap.rTensor Q K.subtype z = 0 → z = 0 := by
    intro z hz
    have h1 : LinearMap.lTensor ↥K P.mkQ z = 0 := by
      apply hQP
      rw [map_zero, ← LinearMap.comp_apply, ← hsqQ, LinearMap.comp_apply, hz, map_zero]
    obtain ⟨y, hy⟩ := (hex z).mp h1
    have h3 : LinearMap.rTensor ↥P K.subtype y = 0 := by
      apply hFinj
      rw [map_zero, ← LinearMap.comp_apply, hsqP, LinearMap.comp_apply, hy, hz]
    have h4 : y = 0 := hP (by rw [h3, map_zero])
    rw [← hy, h4, map_zero]
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  apply (LinearMap.ker_eq_bot (f := LinearMap.lTensor Q K.subtype)).mp
  rw [eq_bot_iff]
  intro z hz
  change z = 0
  apply (TensorProduct.comm R Q K).injective
  rw [map_zero]
  apply main
  rw [LinearMap.rTensor_comm, hz, map_zero]

private theorem tor2_of_annihilated {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    (Q : Type x) [AddCommGroup Q] [Module R Q] (m : ℕ) (hQ : (I ^ m) • (⊤ : Submodule R Q) = ⊥) :
    Function.Injective
      (LinearMap.rTensor Q
        (LinearMap.ker (Finsupp.linearCombination R (id : M → M))).subtype) := by
  induction m generalizing Q with
  | zero =>
    rw [pow_zero, Ideal.one_eq_top, Submodule.top_smul] at hQ
    have hz : ∀ y : Q, y = 0 := by
      intro y
      have hy : y ∈ (⊤ : Submodule R Q) := Submodule.mem_top
      rw [hQ, Submodule.mem_bot] at hy
      exact hy
    have hall :
      ∀ t : ↥(LinearMap.ker (Finsupp.linearCombination R (id : M → M))) ⊗[R] Q, t = 0 := by
      intro t
      induction t using TensorProduct.inductionOn with
      | tmul a q => rw [hz q, TensorProduct.tmul_zero]
      | add a b ha hb => rw [ha, hb, add_zero]
    intro a b _
    rw [hall a, hall b]
  | succ k ih =>
    set P : Submodule R Q := I • (⊤ : Submodule R Q) with hPdef
    have hkP : I ^ k • P = ⊥ := by
      rw [hPdef, smul_smul, ← pow_succ]
      exact hQ
    have hPtop : (I ^ k) • (⊤ : Submodule R ↥P) = ⊥ := by
      have hmap : Submodule.map P.subtype ((I ^ k) • (⊤ : Submodule R ↥P)) = I ^ k • P := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
      have hinj : Function.Injective (Submodule.map P.subtype) :=
        Submodule.map_injective_of_injective Subtype.coe_injective
      apply hinj
      rw [Submodule.map_bot, hmap, hkP]
    have hQkill : I • (⊤ : Submodule R (Q ⧸ P)) = ⊥ := by
      have hmap :
        I • (⊤ : Submodule R (Q ⧸ P)) = Submodule.map P.mkQ (I • (⊤ : Submodule R Q)) := by
        rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_mkQ]
      rw [hmap, ← hPdef, Submodule.mkQ_map_self]
    exact tor2_of_submodule P (ih ↥P hPtop) (tor2_of_smul_eq_bot I hquot htor hQkill)

private theorem lTensor_subtype_injective_of_quotient_annihilated
    {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] (I : Ideal R)
    (hquot : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M))))
    (htor : Function.Injective (TensorProduct.lift ((LinearMap.lsmul R M).comp I.subtype)))
    {Fr : Type x} [AddCommGroup Fr] [Module R Fr] (P : Submodule R Fr) (m : ℕ)
    (h : (I ^ m) • (⊤ : Submodule R (Fr ⧸ P)) = ⊥) :
    Function.Injective (LinearMap.lTensor M P.subtype) :=
  lemmaC_reduction_tor P.mkQ P.mkQ_surjective P.subtype P.subtype_injective
    (LinearMap.exact_subtype_mkQ P) M (tor2_of_annihilated I hquot htor (Fr ⧸ P) m h)

private theorem smul_top_quotient_self {R : Type u} [CommRing R] (A : Ideal R) :
    A • (⊤ : Submodule R (R ⧸ A)) = ⊥ := by
  calc
    A • (⊤ : Submodule R (R ⧸ A)) = A • Submodule.map A.mkQ (⊤ : Submodule R R) := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    _ = Submodule.map A.mkQ (A • (⊤ : Submodule R R)) := by rw [Submodule.map_smul'']
    _ = Submodule.map A.mkQ A := by simp
    _ = ⊥ := A.mkQ_map_self

private theorem smul_top_quotient_of_smul_top
    {R : Type u} [CommRing R] {A : Ideal R} {X : Type x} [AddCommGroup X]
    [Module R X] (hX : A • (⊤ : Submodule R X) = ⊥) (P : Submodule R X) :
    A • (⊤ : Submodule R (X ⧸ P)) = ⊥ := by
  calc
    A • (⊤ : Submodule R (X ⧸ P)) = A • Submodule.map P.mkQ (⊤ : Submodule R X) := by
      rw [Submodule.map_top, Submodule.range_mkQ]
    _ = Submodule.map P.mkQ (A • (⊤ : Submodule R X)) := by rw [Submodule.map_smul'']
    _ = ⊥ := by rw [hX, Submodule.map_bot]

private theorem lTensor_range_subtype_le_smul_top
    {R : Type u} [CommRing R] {M : Type w}
    [AddCommGroup M] [Module R M] {J : Ideal R} (K : Ideal R) (N : Submodule R ↥J)
    (hN : N ≤ Submodule.comap J.subtype (K • (J : Submodule R R))) :
    LinearMap.range (LinearMap.lTensor M N.subtype) ≤ K • (⊤ : Submodule R (M ⊗[R] ↥J)) := by
  have hP : Submodule.map J.subtype (K • (⊤ : Submodule R ↥J)) = K • (J : Submodule R R) := by
    rw [Submodule.map_smul'', Submodule.map_top, Submodule.range_subtype]
  have hsub : Submodule.comap J.subtype (K • (J : Submodule R R)) ≤ K • (⊤ : Submodule R ↥J) := by
    rw [← hP, Submodule.comap_map_eq_of_injective Subtype.val_injective]
  have key :
    ∀ (m : M) (y : ↥J),
      y ∈ K • (⊤ : Submodule R ↥J) → m ⊗ₜ[R] y ∈ K • (⊤ : Submodule R (M ⊗[R] ↥J)) := by
    intro m y hy
    refine Submodule.smul_induction_on hy ?_ ?_
    · intro r hr z _
      rw [TensorProduct.tmul_smul]
      exact Submodule.smul_mem_smul hr Submodule.mem_top
    · intro y z hy hz
      rw [TensorProduct.tmul_add]
      exact Submodule.add_mem _ hy hz
  rintro _ ⟨z, rfl⟩
  induction z using TensorProduct.inductionOn with
  | tmul m y => simpa using key m _ (hsub (hN y.2))
  | add u v hu hv =>
    rw [map_add]; exact Submodule.add_mem _ hu hv

private theorem lTensor_eq_zero_of_comp_injective {A W X Y Z : Type*} [CommRing A]
    [AddCommGroup W] [Module A W] [AddCommGroup X] [Module A X] [AddCommGroup Y] [Module A Y]
    [AddCommGroup Z] [Module A Z] (p : Y →ₗ[A] Z) (g : X →ₗ[A] Y)
    (hp : Function.Injective (p.lTensor W)) {x : W ⊗[A] X} (hx : (p ∘ₗ g).lTensor W x = 0) :
    g.lTensor W x = 0 :=
  hp (by rwa [map_zero, ← LinearMap.comp_apply, ← LinearMap.lTensor_comp])

private theorem of_rTensor_subtype_injective_of_flat_quotient {R : Type u} (S : Type v) (M : Type w)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] [AddCommGroup M] [Module R M]
    [Module S M] [IsScalarTower R S M] [Module.Finite S M] (I : Ideal R) (hI : I ≠ ⊤)
    (hTor : Function.Injective (I.subtype.rTensor M))
    (hflat : Module.Flat (R ⧸ I) (M ⧸ (I • (⊤ : Submodule R M)))) : Module.Flat R M := by
  have htor := lift_lsmul_injective_of_rTensor_injective I
    hTor
  have hIS : I.map (algebraMap R S) ≠ ⊤ := by
    have hIm : I ≤ IsLocalRing.maximalIdeal R := IsLocalRing.le_maximalIdeal hI
    have h1 : I.map (algebraMap R S) ≤ IsLocalRing.maximalIdeal S := by
      rw [Ideal.map_le_iff_le_comap]
      intro r hr
      simp only [Ideal.mem_comap]
      rw [IsLocalRing.mem_maximalIdeal]
      intro hu
      exact (IsLocalRing.mem_maximalIdeal r).mp (hIm hr) (isUnit_of_map_unit (algebraMap R S) r hu)
    exact fun h => (IsLocalRing.maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (h ▸ h1))
  rw [Module.Flat.iff_rTensor_injective']
  intro J
  rw [← LinearMap.lTensor_inj_iff_rTensor_inj]
  have hfin : Module.Finite S (M ⊗[R] ↥J) := by
    have h1 : Module.Finite S (M ⊗[S] (S ⊗[R] ↥J)) := Module.Finite.tensorProduct S M (S ⊗[R] ↥J)
    exact Module.Finite.equiv (TensorProduct.AlgebraTensorModule.cancelBaseChange R S S M ↥J)
  obtain ⟨c, hc⟩ := Ideal.exists_pow_inf_eq_pow_smul I (M := R) J
  have hsmulTop : ∀ A : Ideal R, A • (⊤ : Submodule R R) = A := fun A => by simp
  have hmem :
    ∀ (n : ℕ) (x : M ⊗[R] ↥J),
      LinearMap.lTensor M J.subtype x = 0 → x ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] ↥J)) := by
    intro n x hx
    set L : Ideal R := I ^ (n + c) with hL
    set rho : ↥J →ₗ[R] (R ⧸ L) := L.mkQ ∘ₗ J.subtype with hrho
    set P : Submodule R (R ⧸ L) := LinearMap.range rho with hP
    have hfact : P.subtype ∘ₗ rho.rangeRestrict = rho := by
      ext y; rfl
    have hinj : Function.Injective (LinearMap.lTensor M P.subtype) :=
      lTensor_subtype_injective_of_quotient_annihilated I
        hflat htor P (n + c)
        (smul_top_quotient_of_smul_top
          (smul_top_quotient_self L) P)
    have hxrho : LinearMap.lTensor M rho.rangeRestrict x = 0 := by
      refine lTensor_eq_zero_of_comp_injective _ _ hinj ?_
      rw [hfact, hrho, LinearMap.lTensor_comp, LinearMap.comp_apply, hx, map_zero]
    have hmemrange :
      x ∈ LinearMap.range (LinearMap.lTensor M (LinearMap.ker rho.rangeRestrict).subtype) := by
      rw [←
        LinearMap.exact_iff.mp
          (_root_.lTensor_exact M (LinearMap.exact_subtype_ker_map rho.rangeRestrict)
            (LinearMap.surjective_rangeRestrict rho))]
      exact hxrho
    refine lTensor_range_subtype_le_smul_top (I ^ n) _ (fun y
      hy => ?_) hmemrange
    have hyL : (y : R) ∈ L := by
      rw [LinearMap.ker_rangeRestrict, hrho, LinearMap.ker_comp, Submodule.ker_mkQ,
        Submodule.mem_comap] at hy
      exact hy
    rw [Submodule.mem_comap]
    have hAR := hc (n + c) (Nat.le_add_left c n)
    simp only [Nat.add_sub_cancel, hsmulTop] at hAR
    have hmem2 : (y : R) ∈ I ^ (n + c) ⊓ (J : Submodule R R) := ⟨hyL, y.2⟩
    rw [hAR] at hmem2
    exact Submodule.smul_mono le_rfl inf_le_right hmem2
  have hRS :
    ∀ (n : ℕ) (y : M ⊗[R] ↥J),
      y ∈ I ^ n • (⊤ : Submodule R (M ⊗[R] ↥J)) →
        y ∈ (I.map (algebraMap R S)) ^ n • (⊤ : Submodule S (M ⊗[R] ↥J)) := by
    intro n y hy
    refine Submodule.smul_induction_on hy ?_ (fun a b ha hb => Submodule.add_mem _ ha hb)
    intro r hr z _
    rw [← IsScalarTower.algebraMap_smul S r z]
    refine Submodule.smul_mem_smul ?_ Submodule.mem_top
    rw [← Ideal.map_pow]
    exact Ideal.mem_map_of_mem _ hr
  have hkrull : (⨅ i : ℕ, (I.map (algebraMap R S)) ^ i • (⊤ : Submodule S (M ⊗[R] ↥J))) = ⊥ :=
    Ideal.iInf_pow_smul_eq_bot_of_isLocalRing (I.map (algebraMap R S)) hIS
  have hzero : ∀ x : M ⊗[R] ↥J, LinearMap.lTensor M J.subtype x = 0 → x = 0 := by
    intro x hx
    have hx2 : x ∈ (⨅ i : ℕ, (I.map (algebraMap R S)) ^ i • (⊤ : Submodule S (M ⊗[R] ↥J))) :=
      (Submodule.mem_iInf _).mpr fun i => hRS i x (hmem i x hx)
    rw [hkrull, Submodule.mem_bot] at hx2
    exact hx2
  intro a b hab
  exact sub_eq_zero.mp (hzero (a - b) (by rw [map_sub, hab, sub_self]))

private theorem exists_parameters (R : Type*) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] : ∃ ys : List R,
      (ys.length : WithBot ℕ∞) = ringKrullDim R ∧
      (∀ y ∈ ys, y ∈ maximalIdeal R) ∧ ringKrullDim (R ⧸ Ideal.ofList ys) = 0 := by
  classical
  obtain ⟨s, hs, hcard⟩ := (maximalIdeal R).exists_finset_card_eq_height_of_isNoetherianRing
  have hspan : Ideal.ofList s.toList = Ideal.span (s : Set R) := by
    simp only [Ideal.ofList, Finset.mem_toList]
    rfl
  have hmem : ∀ y ∈ s.toList, y ∈ maximalIdeal R := by
    intro y hy
    exact hs.le (Ideal.subset_span (by simpa using hy))
  have hne : Ideal.ofList s.toList ≠ ⊤ := by
    intro h
    have hle : Ideal.ofList s.toList ≤ maximalIdeal R := by
      rw [Ideal.ofList, Ideal.span_le]
      exact hmem
    rw [h] at hle
    exact (maximalIdeal.isMaximal R).ne_top (top_le_iff.mp hle)
  have : Nontrivial (R ⧸ Ideal.ofList s.toList) := Ideal.Quotient.nontrivial_iff.mpr hne
  refine ⟨s.toList, ?_, hmem, ?_⟩
  · rw [Finset.length_toList, ← maximalIdeal_height_eq_ringKrullDim]
    exact congrArg (fun a : ℕ∞ => (a : WithBot ℕ∞)) hcard
  · apply ringKrullDimZero_iff_ringKrullDim_eq_zero.mp
    apply Ideal.krullDimLE_zero_quotient_iff_forall_minimalPrimes_isMaximal.mpr
    intro p hp
    have hp' : p ∈ (Ideal.span (s : Set R)).minimalPrimes := hspan ▸ hp
    have hpmax : p ≤ maximalIdeal R := le_maximalIdeal hp'.isPrime.ne_top
    have heq : p = maximalIdeal R := le_antisymm hpmax (hs.2 hp'.1 hpmax)
    exact heq ▸ maximalIdeal.isMaximal R

private theorem regular_of_dimension_eq
    (S : Type*) [CommRing S] [IsLocalRing S] [IsNoetherianRing S]
    (hCM : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) = ringKrullDim S)
    (xs : List S) (hmem : ∀ x ∈ xs, x ∈ maximalIdeal S)
    (hdim : ringKrullDim (S ⧸ Ideal.ofList xs) + xs.length = ringKrullDim S) :
    IsWeaklyRegular S xs := by
  classical
  let I := Ideal.ofList xs
  have hI : I ≠ ⊤ := by
    intro h
    have hle : I ≤ maximalIdeal S := Ideal.span_le.mpr hmem
    exact (maximalIdeal.isMaximal S).ne_top (top_le_iff.mp (h ▸ hle))
  have : Nontrivial (S ⧸ I) := Ideal.Quotient.nontrivial_iff.mpr hI
  have : IsLocalRing (S ⧸ I) := IsLocalRing.of_surjective' (Ideal.Quotient.mk I)
    Ideal.Quotient.mk_surjective
  obtain ⟨zs, hzlen, hzmem, hzdim⟩ := exists_parameters (S ⧸ I)
  obtain ⟨ys, hys⟩ := Function.Surjective.list_map (Ideal.Quotient.mk_surjective (I := I)) zs
  have hymem : ∀ y ∈ ys, y ∈ maximalIdeal S := by
    intro y hy
    rw [mem_maximalIdeal]
    intro hu
    exact (mem_maximalIdeal _).mp
      (hzmem _ (hys ▸ List.mem_map.mpr ⟨y, hy, rfl⟩)) (hu.map (Ideal.Quotient.mk I))
  have hyslen : (ys.length : WithBot ℕ∞) = ringKrullDim (S ⧸ I) := by
    rw [← hzlen, ← hys, List.length_map]
  have hlen : ((xs ++ ys).length : WithBot ℕ∞) = ringKrullDim S := by
    rw [List.length_append, Nat.cast_add, hyslen, add_comm]
    exact hdim
  have hquot : ringKrullDim (S ⧸ Ideal.ofList (xs ++ ys)) = 0 := by
    rw [Ideal.ofList_append, ← ringKrullDim_eq_of_ringEquiv
      (DoubleQuot.quotQuotEquivQuotSup I (Ideal.ofList ys))]
    rw [Ideal.map_ofList, hys]
    exact hzdim
  have hreg := IsLocalRing.isRegular_of_systemOfParameters hCM hlen.symm (xs ++ ys) rfl
    (List.forall_mem_append.mpr ⟨hmem, hymem⟩) hquot
  exact ((isWeaklyRegular_append_iff S xs ys).mp hreg.toIsWeaklyRegular).1

private def fibreEquiv {R S : Type*} [CommRing R] [CommRing S] [Algebra R S] (I : Ideal R) :
    (S ⧸ (I • (⊤ : Submodule R S))) ≃ₗ[R] (S ⧸ I.map (algebraMap R S)) :=
  (Submodule.quotEquivOfEq _ _ (Ideal.smul_top_eq_map I)).trans
    (Submodule.Quotient.restrictScalarsEquiv R _)

private lemma flat_of_maximalIdeal_eq_bot (R : Type u) [CommRing R] [IsLocalRing R] (M : Type v)
    [AddCommGroup M] [Module R M] (h : maximalIdeal R = ⊥) : Module.Flat R M :=
  let : Field R := (IsLocalRing.isField_iff_maximalIdeal_eq.mpr h).toField
  Module.Flat.of_free

private lemma isLocalHom_algebraMap_quotient {R : Type u} {S : Type v} [CommRing R] [CommRing S]
    [IsLocalRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] (I : Ideal R)
    [IsLocalRing (S ⧸ I.map (algebraMap R S))] :
    IsLocalHom (algebraMap (R ⧸ I) (S ⧸ I.map (algebraMap R S))) where
  map_nonunit a ha := by
    have : IsLocalHom (Ideal.Quotient.mk (I.map (algebraMap R S))) :=
      IsLocalHom.of_surjective _ Ideal.Quotient.mk_surjective
    obtain ⟨r, rfl⟩ := Ideal.Quotient.mk_surjective a
    rw [Ideal.Quotient.algebraMap_quotient_map_quotient] at ha
    exact (IsLocalHom.map_nonunit (f := algebraMap R S) r
      (IsLocalHom.map_nonunit (f := Ideal.Quotient.mk _) _ ha)).map _

private theorem flat_of_isSMulRegular_of_flat_quotient {R : Type u} (S : Type v) [CommRing R]
    [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R] [IsNoetherianRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)] {x : R} (hI : Ideal.span {x} ≠ ⊤)
    (hreg : IsSMulRegular S x)
    (hflat : Module.Flat (R ⧸ Ideal.span {x}) (S ⧸ (Ideal.span {x}).map (algebraMap R S))) :
    Module.Flat R S :=
  of_rTensor_subtype_injective_of_flat_quotient S S (Ideal.span {x})
    hI
    (MathlibExt.RingTheory.MiracleFlatness.rTensor_subtype_span_singleton_injective_of_isSMulRegular
      S hreg)
    (Module.Flat.of_linearEquiv
      ((fibreEquiv _).extendScalarsOfSurjective Ideal.Quotient.mk_surjective))

private theorem flat_of_isWeaklyRegular_of_ofList_eq_maximalIdeal {R : Type u} (S : Type v)
    [CommRing R] [CommRing S] [IsLocalRing R] [IsLocalRing S] [IsNoetherianRing R]
    [IsNoetherianRing S] [Algebra R S] [IsLocalHom (algebraMap R S)] (n : ℕ) (xs : List R)
    (hlen : xs.length = n) (hspan : Ideal.ofList xs = maximalIdeal R)
    (hreg : IsWeaklyRegular S xs) : Module.Flat R S := by
  induction n generalizing R S with
  | zero =>
    obtain rfl : xs = [] := List.length_eq_zero_iff.mp hlen
    exact flat_of_maximalIdeal_eq_bot R S (by rw [← hspan, Ideal.ofList_nil])
  | succ n ih =>
    obtain ⟨x, ys, rfl⟩ : ∃ x ys, xs = x :: ys := by
      cases xs with
      | nil => simp at hlen
      | cons x ys => exact ⟨x, ys, rfl⟩
    obtain ⟨hxreg, hysreg⟩ := (isWeaklyRegular_cons_iff S x ys).mp hreg
    have hxm : x ∈ maximalIdeal R := hspan ▸ Ideal.subset_span (by simp)
    have hIne : Ideal.span {x} ≠ (⊤ : Ideal R) := by
      simpa [Ideal.span_singleton_eq_top] using (mem_maximalIdeal x).mp hxm
    have hJne : (Ideal.span {x}).map (algebraMap R S) ≠ (⊤ : Ideal S) := by
      rw [Ideal.map_span, Set.image_singleton, ne_eq, Ideal.span_singleton_eq_top]
      exact fun hu => (mem_maximalIdeal x).mp hxm (isUnit_of_map_unit _ x hu)
    have : Nontrivial (R ⧸ Ideal.span {x}) := Ideal.Quotient.nontrivial_iff.mpr hIne
    have := IsLocalRing.of_surjective' (Ideal.Quotient.mk (Ideal.span {x}))
      Ideal.Quotient.mk_surjective
    have : Nontrivial (S ⧸ (Ideal.span {x}).map (algebraMap R S)) :=
      Ideal.Quotient.nontrivial_iff.mpr hJne
    have := IsLocalRing.of_surjective'
      (Ideal.Quotient.mk ((Ideal.span {x}).map (algebraMap R S))) Ideal.Quotient.mk_surjective
    have := isLocalHom_algebraMap_quotient (S := S) (Ideal.span {x})
    have hequiv : QuotSMulTop x S ≃ₗ[R] (S ⧸ (Ideal.span {x}).map (algebraMap R S)) :=
      (Submodule.quotEquivOfEq _ _
        (Submodule.ideal_span_singleton_smul x (⊤ : Submodule R S)).symm).trans (fibreEquiv _)
    refine flat_of_isSMulRegular_of_flat_quotient S hIne hxreg
      (ih (S ⧸ (Ideal.span {x}).map (algebraMap R S)) (ys.map (Ideal.Quotient.mk _))
        (by simpa using hlen)
          (by
            rw [← Ideal.map_ofList, ← IsLocalRing.map_maximalIdeal_of_surjective
              (Ideal.Quotient.mk (Ideal.span {x})) Ideal.Quotient.mk_surjective, ← hspan,
              Ideal.ofList_cons, Ideal.map_sup, Ideal.map_quotient_self, bot_sup_eq]) ?_)
    rw [← Ideal.Quotient.algebraMap_eq]
    exact (isWeaklyRegular_map_algebraMap_iff _ _ ys).mpr
      ((hequiv.isWeaklyRegular_congr ys).mp hysreg)

private lemma exists_ofList_eq_maximalIdeal_length_eq_spanFinrank (R : Type u) [CommRing R]
    [IsLocalRing R] [IsNoetherianRing R] : ∃ xs : List R, Ideal.ofList xs = maximalIdeal R ∧
      xs.length = (maximalIdeal R).spanFinrank := by
  obtain ⟨t, hcard, hspan⟩ :=
    (IsNoetherian.noetherian (maximalIdeal R)).exists_span_finset_card_eq_spanFinrank
  refine ⟨t.toList, ?_, by simpa using hcard⟩
  have hset : {r | r ∈ t.toList} = (↑t : Set R) := by ext r; simp
  rw [Ideal.ofList, hset]
  exact hspan
/-- Miracle flatness for a local algebra over a regular local ring: if `R → S` is a local
homomorphism from a regular local ring `R` to a Noetherian local ring `S` that is Cohen–Macaulay
(`depth S = dim S`, with `S` as an `S`-module) and `dim S = dim R + dim (S ⧸ 𝔪_R S)`, then `S` is
flat over `R`. The closed fiber `S ⧸ 𝔪_R S` is formed using the same algebra map that defines
`Module.Flat R S`.
Source: The Stacks Project, Tag 00R4. -/
public theorem miracleFlatness
    (R S : Type*) [CommRing R] [CommRing S]
    [IsRegularLocalRing R] [IsNoetherianRing S] [IsLocalRing S]
    [Algebra R S] [IsLocalHom (algebraMap R S)]
    (hCM : (IsLocalRing.depth (ModuleCat.of S S) : WithBot ℕ∞) =
      ringKrullDim S)
    (hDim : ringKrullDim S = ringKrullDim R +
      ringKrullDim (S ⧸ (IsLocalRing.maximalIdeal R).map
        (algebraMap R S))) :
    Module.Flat R S
    := by
  classical
  obtain ⟨xs, hspan, hlen⟩ := exists_ofList_eq_maximalIdeal_length_eq_spanFinrank R
  have hdimeq : ringKrullDim (S ⧸ Ideal.ofList (xs.map (algebraMap R S))) +
      (xs.map (algebraMap R S)).length = ringKrullDim S := by
    rw [← Ideal.map_ofList, hspan, hDim, List.length_map, hlen,
      IsRegularLocalRing.spanFinrank_maximalIdeal, add_comm]
  have hreg : IsWeaklyRegular S (xs.map (algebraMap R S)) :=
    regular_of_dimension_eq S hCM _ (by
      rintro y hy
      obtain ⟨r, hr, rfl⟩ := List.mem_map.mp hy
      exact map_maximalIdeal_le (algebraMap R S)
        (Ideal.mem_map_of_mem _ (hspan ▸ Ideal.subset_span hr))) hdimeq
  exact flat_of_isWeaklyRegular_of_ofList_eq_maximalIdeal S xs.length xs rfl hspan
    ((isWeaklyRegular_map_algebraMap_iff S S xs).mp hreg)

end MathlibExt.RingTheory.MiracleFlatnessMiracleFlatness
