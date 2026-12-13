/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
Author: @toskua, Avocado
-/

module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.BaerSum
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Negation
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Split
public meta import Mathlib.Tactic.Abel
public meta import Mathlib.Tactic.Ring

/-!
# Baer commutativity, zero and inverses for framed square-zero extensions

The literal binary fiber quotient carries the sum of the two kernel framings. Swapping its
coordinates proves commutativity. The maps (x,(s,m)) ↦ x + ι(m) and
(x,y) ↦ (proj x, kerIso (x-y)) give the split zero and inverse laws. Every equivalence fixes
the base algebra and coefficient module. These laws are proved on the explicit representatives
and then on their quotient classes, before the abelian-group instance is installed.
-/

@[expose] public section

open CategoryTheory Limits

universe u v

namespace CommAlgCat

variable {k : Type v} [CommRing k]

/-- A surjective algebra map out of a binary fiber whose kernel is exactly
the Baer ideal induces a framed equivalence from the binary representative.
The two final hypotheses pin the projection and the fixed coefficient
framing, so the resulting equivalence is an equivalence of extensions. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep_of_surjective
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ target : FramedSquareZeroExtension S M)
    (f : ↥(e₁.baerFiber e₂) →ₐ[k] ↥target.E)
    (hf : Function.Surjective f)
    (hker : RingHom.ker f.toRingHom = e₁.baerIdeal e₂)
    (hproj : ∀ x, target.proj.hom (f x) = e₁.baerFiberProj e₂ x)
    (hframe : ∀
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom))
      (h : f z.val ∈ target.ker),
      target.kerIso ⟨f z.val, h⟩ = e₁.baerFiberKernelSum e₂ z) :
    FramedSquareZeroExtension.Equiv (e₁.baerSumRep e₂) target := by
  let kerEquiv :
      (↥(e₁.baerFiber e₂) ⧸ e₁.baerIdeal e₂) ≃ₐ[k]
        (↥(e₁.baerFiber e₂) ⧸ RingHom.ker f.toRingHom) :=
    Ideal.quotientEquivAlg (e₁.baerIdeal e₂) (RingHom.ker f.toRingHom)
      (AlgEquiv.refl : ↥(e₁.baerFiber e₂) ≃ₐ[k] ↥(e₁.baerFiber e₂))
      (by simpa using hker)
  let firstEquiv :
      (↥(e₁.baerFiber e₂) ⧸ RingHom.ker f.toRingHom) ≃ₐ[k] ↥target.E :=
    Ideal.quotientKerAlgEquivOfSurjective hf
  let qEquiv :
      (↥(e₁.baerFiber e₂) ⧸ e₁.baerIdeal e₂) ≃ₐ[k] ↥target.E :=
    kerEquiv.trans firstEquiv
  let qIso : (e₁.baerSumRep e₂).E ≅ target.E := CommAlgCat.isoMk qEquiv
  have hkerApply (x : ↥(e₁.baerFiber e₂)) :
      kerEquiv (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) =
        Ideal.Quotient.mk (RingHom.ker f.toRingHom) x := by
    rfl
  have hfirstApply (x : ↥(e₁.baerFiber e₂)) :
      firstEquiv (Ideal.Quotient.mk (RingHom.ker f.toRingHom) x) = f x :=
    Ideal.quotientKerAlgEquivOfSurjective_mk hf x
  have hqapply (x : ↥(e₁.baerFiber e₂)) :
      qIso.hom.hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x) = f x := by
    change firstEquiv (kerEquiv
      (Ideal.Quotient.mk (e₁.baerIdeal e₂) x)) = f x
    rw [hkerApply, hfirstApply]
  have hqproj : qIso.hom ≫ target.proj = (e₁.baerSumRep e₂).proj := by
    ext y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (e₁.baerIdeal e₂) y
    change target.proj.hom
        (qIso.hom.hom (Ideal.Quotient.mk (e₁.baerIdeal e₂) x)) =
      (e₁.baerQuotientProj e₂).hom
        (Ideal.Quotient.mk (e₁.baerIdeal e₂) x)
    rw [hqapply, e₁.baerQuotientProj_mk]
    exact hproj x
  refine ⟨qIso, hqproj, ?_⟩
  intro x hx
  obtain ⟨z, hz⟩ := e₁.baerKernelMap_surjective e₂ x
  subst x
  have hfmem : f z.val ∈ target.ker := by
    rw [← hqapply z.val]
    exact hx
  have hsub :
      (⟨qIso.hom.hom (e₁.baerKernelMap e₂ z).val, hx⟩ : ↥target.ker) =
        ⟨f z.val, hfmem⟩ := by
    apply Subtype.ext
    exact hqapply z.val
  calc
    target.kerIso
        ⟨qIso.hom.hom (e₁.baerKernelMap e₂ z).val, hx⟩ =
        target.kerIso ⟨f z.val, hfmem⟩ := congrArg target.kerIso hsub
    _ = e₁.baerFiberKernelSum e₂ z := hframe z hfmem
    _ = (e₁.baerSumRep e₂).kerIso (e₁.baerKernelMap e₂ z) :=
      (e₁.baerFiberKernelSum_apply e₂ z).trans
        (e₁.baerSumRep_kerIso_map e₂ z).symm

/-- Swapping the two literal fiber coordinates induces a framed equivalence
between the two orders of the binary Baer representative. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep_comm
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e₁ e₂ : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv (e₁.baerSumRep e₂) (e₂.baerSumRep e₁) := by
  let swapProd : (↥e₁.E × ↥e₂.E) ≃ₐ[k] (↥e₂.E × ↥e₁.E) :=
    AlgEquiv.ofRingEquiv
      (f := (RingEquiv.prodComm : (↥e₁.E × ↥e₂.E) ≃+* (↥e₂.E × ↥e₁.E)))
      (fun _ => rfl)
  let f : ↥(e₁.baerFiber e₂) →ₐ[k] ↥(e₂.baerFiber e₁) :=
    (swapProd.toAlgHom.comp (e₁.baerFiber e₂).val).codRestrict
      (e₂.baerFiber e₁) (fun x => by
        change e₂.proj.hom x.val.2 = e₁.proj.hom x.val.1
        exact x.property.symm)
  let g : ↥(e₂.baerFiber e₁) →ₐ[k] ↥(e₁.baerFiber e₂) :=
    (swapProd.symm.toAlgHom.comp (e₂.baerFiber e₁).val).codRestrict
      (e₁.baerFiber e₂) (fun x => by
        change e₁.proj.hom x.val.2 = e₂.proj.hom x.val.1
        exact x.property.symm)
  have hfg : f.comp g = AlgHom.id k ↥(e₂.baerFiber e₁) := by
    ext x <;> simp [f, g, swapProd]
  have hgf : g.comp f = AlgHom.id k ↥(e₁.baerFiber e₂) := by
    ext x <;> simp [f, g, swapProd]
  let swapFiber : ↥(e₁.baerFiber e₂) ≃ₐ[k] ↥(e₂.baerFiber e₁) :=
    AlgEquiv.ofAlgHom f g hfg hgf
  have hswapProj (x : ↥(e₁.baerFiber e₂)) :
      e₂.baerFiberProj e₁ (swapFiber x) = e₁.baerFiberProj e₂ x := by
    change e₂.proj.hom x.val.2 = e₁.proj.hom x.val.1
    exact x.property.symm
  let swapKer
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      ↥(RingHom.ker (e₂.baerFiberProj e₁).toRingHom) :=
    ⟨swapFiber z.val, (hswapProj z.val).trans z.property⟩
  have hswapCoords
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      e₂.baerFiberKernelAddEquiv e₁ (swapKer z) =
        ((e₁.baerFiberKernelAddEquiv e₂ z).2,
          (e₁.baerFiberKernelAddEquiv e₂ z).1) := by
    rfl
  have hswapSum
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom)) :
      e₂.baerFiberKernelSum e₁ (swapKer z) =
        e₁.baerFiberKernelSum e₂ z := by
    rw [e₂.baerFiberKernelSum_apply, e₁.baerFiberKernelSum_apply,
      hswapCoords]
    exact add_comm _ _
  have hswapIdeal (x : ↥(e₁.baerFiber e₂)) :
      swapFiber x ∈ e₂.baerIdeal e₁ ↔ x ∈ e₁.baerIdeal e₂ := by
    constructor
    · intro hx
      obtain ⟨hx0, hsum0⟩ := (e₂.mem_baerIdeal e₁ (swapFiber x)).mp hx
      have hx0' : e₁.baerFiberProj e₂ x = 0 :=
        (hswapProj x).symm.trans hx0
      let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) := ⟨x, hx0'⟩
      refine (e₁.mem_baerIdeal e₂ x).mpr ⟨hx0', ?_⟩
      exact (hswapSum z).symm.trans hsum0
    · intro hx
      obtain ⟨hx0, hsum0⟩ := (e₁.mem_baerIdeal e₂ x).mp hx
      let z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom) := ⟨x, hx0⟩
      refine (e₂.mem_baerIdeal e₁ (swapFiber x)).mpr
        ⟨(hswapProj x).trans hx0, ?_⟩
      change e₂.baerFiberKernelSum e₁ (swapKer z) = 0
      exact (hswapSum z).trans hsum0
  let qMap := Ideal.Quotient.mkₐ k (e₂.baerIdeal e₁)
  let raw : ↥(e₁.baerFiber e₂) →ₐ[k] ↥(e₂.baerSumRep e₁).E :=
    qMap.comp swapFiber.toAlgHom
  have raw_surjective : Function.Surjective raw := by
    intro y
    obtain ⟨x, rfl⟩ := Ideal.Quotient.mkₐ_surjective k (e₂.baerIdeal e₁) y
    refine ⟨swapFiber.symm x, ?_⟩
    change Ideal.Quotient.mk (e₂.baerIdeal e₁)
      (swapFiber (swapFiber.symm x)) = Ideal.Quotient.mk (e₂.baerIdeal e₁) x
    rw [swapFiber.apply_symm_apply]
  have raw_ker : RingHom.ker raw.toRingHom = e₁.baerIdeal e₂ := by
    ext x
    rw [RingHom.mem_ker]
    change Ideal.Quotient.mk (e₂.baerIdeal e₁) (swapFiber x) = 0 ↔ _
    rw [Ideal.Quotient.eq_zero_iff_mem, hswapIdeal]
  have raw_proj (x : ↥(e₁.baerFiber e₂)) :
      (e₂.baerSumRep e₁).proj.hom (raw x) = e₁.baerFiberProj e₂ x := by
    change (e₂.baerQuotientProj e₁).hom
        (Ideal.Quotient.mk (e₂.baerIdeal e₁) (swapFiber x)) = _
    rw [e₂.baerQuotientProj_mk]
    exact hswapProj x
  have raw_frame
      (z : ↥(RingHom.ker (e₁.baerFiberProj e₂).toRingHom))
      (h : raw z.val ∈ (e₂.baerSumRep e₁).ker) :
      (e₂.baerSumRep e₁).kerIso ⟨raw z.val, h⟩ =
        e₁.baerFiberKernelSum e₂ z := by
    have hsub : (⟨raw z.val, h⟩ : ↥(e₂.baerSumRep e₁).ker) =
        e₂.baerKernelMap e₁ (swapKer z) := by
      apply Subtype.ext
      rfl
    rw [hsub, e₂.baerSumRep_kerIso_map]
    exact hswapSum z
  exact FramedSquareZeroExtension.Equiv.baerSumRep_of_surjective e₁ e₂
    (e₂.baerSumRep e₁) raw raw_surjective raw_ker raw_proj raw_frame

/-- Baer addition on extension classes is commutative before any group
instance is installed. -/
theorem exalcommAdd_comm (S : CommAlgCat.{u} k) (M : ModuleCat.{u} ↥S)
    (x y : Exalcomm S M) : exalcommAdd S M x y = exalcommAdd S M y x := by
  refine Quotient.inductionOn x ?_
  intro e₁
  refine Quotient.inductionOn y ?_
  intro e₂
  change Quotient.mk' (e₁.baerSumRep e₂) = Quotient.mk' (e₂.baerSumRep e₁)
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.baerSumRep_comm e₁ e₂)

/-- Adding the split extension on the right gives a framed extension
equivalent to the original extension. The raw fiber map is
`(x, (s, m)) ↦ x + ι(m)`, where `ι` is the fixed kernel framing. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep_split
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv (e.baerSumRep (FramedSquareZeroExtension.split S M)) e := by
  letI := e.kerMod
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  let split := FramedSquareZeroExtension.split S M
  let ι : M.carrier → ↥e.E := fun m => (e.kerIso.symm m).val
  have iota_zero : ι 0 = 0 :=
    congrArg Subtype.val (e.kerIso.symm.map_zero)
  have iota_add (m n : M.carrier) : ι (m + n) = ι m + ι n :=
    congrArg Subtype.val (e.kerIso.symm.map_add m n)
  have iota_smul (s : ↥S) (m : M.carrier) :
      ι (s • m) = ((s • e.kerIso.symm m : ↥e.ker) : ↥e.E) :=
    congrArg Subtype.val (e.kerIso.symm.map_smul s m)
  have iota_proj (m : M.carrier) : e.proj.hom (ι m) = 0 := by
    have hm : (e.kerIso.symm m).val ∈ RingHom.ker e.proj.hom.toRingHom := by
      rw [← e.ker_eq]
      exact (e.kerIso.symm m).property
    exact RingHom.mem_ker.mp hm
  have iota_sq (m n : M.carrier) : ι m * ι n = 0 := by
    have h := Ideal.mul_mem_mul (e.kerIso.symm m).property
      (e.kerIso.symm n).property
    rw [e.sqZero] at h
    exact Ideal.mem_bot.mp h
  have lift_mul (a : ↥e.E) (s : ↥S) (ha : e.proj.hom a = s)
      (m : M.carrier) : a * ι m = ι (s • m) := by
    calc
      a * ι m = ((s • e.kerIso.symm m : ↥e.ker) : ↥e.E) :=
        (e.smul_eq_lift_mul s (e.kerIso.symm m) a ha).symm
      _ = ι (s • m) := (iota_smul s m).symm
  have op_smul_eq (s : ↥S) (m : M.carrier) :
      (MulOpposite.op s) • m = s • m := rfl
  let raw : ↥(e.baerFiber split) →ₐ[k] ↥e.E :=
    { toFun := fun x => x.val.1 + ι x.val.2.snd
      map_zero' := by
        change 0 + ι 0 = 0
        rw [iota_zero, add_zero]
      map_add' := by
        intro x y
        change (x.val.1 + y.val.1) + ι (x.val.2.snd + y.val.2.snd) =
          (x.val.1 + ι x.val.2.snd) + (y.val.1 + ι y.val.2.snd)
        rw [iota_add]
        ac_rfl
      map_one' := by
        change 1 + ι 0 = 1
        rw [iota_zero, add_zero]
      map_mul' := by
        intro x y
        have hx : e.proj.hom x.val.1 = x.val.2.fst := x.property
        have hy : e.proj.hom y.val.1 = y.val.2.fst := y.property
        change x.val.1 * y.val.1 +
            ι (x.val.2.fst • y.val.2.snd +
              (MulOpposite.op y.val.2.fst) • x.val.2.snd) =
          (x.val.1 + ι x.val.2.snd) * (y.val.1 + ι y.val.2.snd)
        rw [op_smul_eq, iota_add,
          ← lift_mul x.val.1 x.val.2.fst hx y.val.2.snd,
          ← lift_mul y.val.1 y.val.2.fst hy x.val.2.snd,
          add_mul, mul_add, mul_add, iota_sq, add_zero,
          mul_comm (ι x.val.2.snd) y.val.1]
        ac_rfl
      commutes' := by
        intro r
        change algebraMap k ↥e.E r + ι 0 = algebraMap k ↥e.E r
        rw [iota_zero, add_zero] }
  have raw_surjective : Function.Surjective raw := by
    intro x
    let y : ↥(e.baerFiber split) :=
      ⟨(x, TrivSqZeroExt.inl (e.proj.hom x)), rfl⟩
    refine ⟨y, ?_⟩
    change x + ι 0 = x
    rw [iota_zero, add_zero]
  have raw_proj (x : ↥(e.baerFiber split)) :
      e.proj.hom (raw x) = e.baerFiberProj split x := by
    change e.proj.hom (x.val.1 + ι x.val.2.snd) = e.proj.hom x.val.1
    rw [map_add, iota_proj, add_zero]
  have raw_ker : RingHom.ker raw.toRingHom = e.baerIdeal split := by
    ext x
    rw [RingHom.mem_ker]
    change x.val.1 + ι x.val.2.snd = 0 ↔ _
    constructor
    · intro hx
      have hx0 : e.baerFiberProj split x = 0 := by
        change e.proj.hom x.val.1 = 0
        have hp := congrArg e.proj.hom hx
        simpa [map_add, iota_proj] using hp
      let z : ↥(RingHom.ker (e.baerFiberProj split).toRingHom) := ⟨x, hx0⟩
      let a : ↥e.ker := ⟨x.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e split z⟩
      let b : ↥e.ker := e.kerIso.symm x.val.2.snd
      have hab : a + b = 0 := by
        apply Subtype.ext
        exact hx
      have hsum : e.kerIso a + x.val.2.snd = 0 := by
        have h := congrArg e.kerIso hab
        simpa [b] using h
      refine (e.mem_baerIdeal split x).mpr ⟨hx0, ?_⟩
      rw [e.baerFiberKernelSum_apply]
      change e.kerIso a + x.val.2.snd = 0
      exact hsum
    · intro hx
      obtain ⟨hx0, hsum⟩ := (e.mem_baerIdeal split x).mp hx
      let z : ↥(RingHom.ker (e.baerFiberProj split).toRingHom) := ⟨x, hx0⟩
      let a : ↥e.ker := ⟨x.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e split z⟩
      let b : ↥e.ker := e.kerIso.symm x.val.2.snd
      have hsum' : e.kerIso a + x.val.2.snd = 0 := by
        rw [e.baerFiberKernelSum_apply] at hsum
        change e.kerIso a + x.val.2.snd = 0 at hsum
        exact hsum
      have hab : a + b = 0 := by
        apply e.kerIso.injective
        simpa [b] using hsum'
      exact congrArg Subtype.val hab
  have raw_frame
      (z : ↥(RingHom.ker (e.baerFiberProj split).toRingHom))
      (h : raw z.val ∈ e.ker) :
      e.kerIso ⟨raw z.val, h⟩ = e.baerFiberKernelSum split z := by
    let a : ↥e.ker := ⟨z.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e split z⟩
    let b : ↥e.ker := e.kerIso.symm z.val.val.2.snd
    have hsub : (⟨raw z.val, h⟩ : ↥e.ker) = a + b := by
      apply Subtype.ext
      rfl
    rw [hsub, map_add, e.baerFiberKernelSum_apply]
    change e.kerIso a + e.kerIso b = e.kerIso a + z.val.val.2.snd
    rw [show e.kerIso b = z.val.val.2.snd from e.kerIso.apply_symm_apply _]
  exact FramedSquareZeroExtension.Equiv.baerSumRep_of_surjective e split e raw
    raw_surjective raw_ker raw_proj raw_frame

/-- Adding the split extension on the left is equivalent to the original
extension, by coordinate-swap commutativity followed by the right zero law. -/
theorem FramedSquareZeroExtension.Equiv.split_baerSumRep
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv ((FramedSquareZeroExtension.split S M).baerSumRep e) e :=
  (FramedSquareZeroExtension.setoid S M).iseqv.trans
    (FramedSquareZeroExtension.Equiv.baerSumRep_comm (FramedSquareZeroExtension.split S M) e)
    (FramedSquareZeroExtension.Equiv.baerSumRep_split e)

/-- The split extension is a right zero for Baer addition on classes. -/
theorem exalcommAdd_split_right (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (x : Exalcomm S M) :
    exalcommAdd S M x (Quotient.mk' (FramedSquareZeroExtension.split S M)) = x := by
  refine Quotient.inductionOn x ?_
  intro e
  change Quotient.mk' (e.baerSumRep (FramedSquareZeroExtension.split S M)) = Quotient.mk' e
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.baerSumRep_split e)

/-- The split extension is a left zero for Baer addition on classes. -/
theorem exalcommAdd_split_left (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (x : Exalcomm S M) :
    exalcommAdd S M (Quotient.mk' (FramedSquareZeroExtension.split S M)) x = x := by
  refine Quotient.inductionOn x ?_
  intro e
  change Quotient.mk' ((FramedSquareZeroExtension.split S M).baerSumRep e) = Quotient.mk' e
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.split_baerSumRep e)

/-- The sum of an extension with its negated framing is equivalent to the
split extension. On the raw fiber the map is
`(x, y) ↦ (proj x, kerIso (x - y))`. -/
theorem FramedSquareZeroExtension.Equiv.baerSumRep_neg
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv (e.baerSumRep e.neg) (FramedSquareZeroExtension.split S M) := by
  letI := e.kerMod
  letI : Module k M.carrier := Module.compHom M.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S M.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : Module (↥S)ᵐᵒᵖ M.carrier :=
    Module.compHom M.carrier (RingEquiv.toOpposite ↥S).symm.toRingHom
  letI : IsCentralScalar ↥S M.carrier := ⟨fun _ _ => rfl⟩
  let split := FramedSquareZeroExtension.split S M
  let ι : M.carrier → ↥e.E := fun m => (e.kerIso.symm m).val
  have iota_proj (m : M.carrier) : e.proj.hom (ι m) = 0 := by
    have hm : (e.kerIso.symm m).val ∈ RingHom.ker e.proj.hom.toRingHom := by
      rw [← e.ker_eq]
      exact (e.kerIso.symm m).property
    exact RingHom.mem_ker.mp hm
  let diff : ↥(e.baerFiber e.neg) → ↥e.ker := fun x =>
    let y : ↥e.E := x.val.2
    ⟨x.val.1 - y, by
      have hp : e.proj.hom x.val.1 = e.proj.hom y := x.property
      have hp' : e.proj.hom.toRingHom x.val.1 =
          e.proj.hom.toRingHom y := hp
      have hmem : x.val.1 - y ∈ RingHom.ker e.proj.hom.toRingHom := by
        rw [RingHom.mem_ker, map_sub, hp', sub_self]
      simpa only [e.ker_eq] using hmem⟩
  have mul_frame (a : ↥e.E) (s : ↥S) (ha : e.proj.hom a = s)
      (z : ↥e.ker) (h : a * z.val ∈ e.ker) :
      e.kerIso ⟨a * z.val, h⟩ = s • e.kerIso z := by
    have hsub : (⟨a * z.val, h⟩ : ↥e.ker) = s • z := by
      apply Subtype.ext
      exact (e.smul_eq_lift_mul s z a ha).symm
    rw [hsub]
    exact e.kerIso.map_smul s z
  have hsum_diff
      (z : ↥(RingHom.ker (e.baerFiberProj e.neg).toRingHom)) :
      e.baerFiberKernelSum e.neg z = e.kerIso (diff z.val) := by
    let a : ↥e.ker := ⟨z.val.val.1, FramedSquareZeroExtension.baerFiberKernel_fst_mem e e.neg z⟩
    let b : ↥e.ker :=
      ⟨(show ↥e.E from z.val.val.2), by
        exact FramedSquareZeroExtension.baerFiberKernel_snd_mem e e.neg z⟩
    have hdiff : diff z.val = a - b := by
      apply Subtype.ext
      rfl
    rw [e.baerFiberKernelSum_apply]
    calc
      e.kerIso a + -(e.kerIso b) = e.kerIso a - e.kerIso b :=
        (sub_eq_add_neg _ _).symm
      _ = e.kerIso (a - b) := (e.kerIso.map_sub a b).symm
      _ = e.kerIso (diff z.val) := congrArg e.kerIso hdiff.symm
  have op_smul_eq (s : ↥S) (m : M.carrier) :
      (MulOpposite.op s) • m = s • m := rfl
  let raw : ↥(e.baerFiber e.neg) →ₐ[k] ↥split.E :=
    { toFun := fun x => (e.baerFiberProj e.neg x, e.kerIso (diff x))
      map_zero' := by
        apply TrivSqZeroExt.ext
        · exact map_zero (e.baerFiberProj e.neg)
        · change e.kerIso (diff 0) = 0
          have h : diff 0 = 0 := by
            apply Subtype.ext
            exact sub_self (0 : ↥e.E)
          rw [h, map_zero]
      map_add' := by
        intro x y
        apply TrivSqZeroExt.ext
        · exact map_add (e.baerFiberProj e.neg) x y
        · change e.kerIso (diff (x + y)) =
            e.kerIso (diff x) + e.kerIso (diff y)
          rw [← e.kerIso.map_add]
          apply congrArg e.kerIso
          apply Subtype.ext
          change (x.val.1 + y.val.1) -
              ((show ↥e.E from x.val.2) + (show ↥e.E from y.val.2)) =
            (x.val.1 - (show ↥e.E from x.val.2)) +
              (y.val.1 - (show ↥e.E from y.val.2))
          abel
      map_one' := by
        apply TrivSqZeroExt.ext
        · exact map_one (e.baerFiberProj e.neg)
        · change e.kerIso (diff 1) = 0
          have h : diff 1 = 0 := by
            apply Subtype.ext
            exact sub_self (1 : ↥e.E)
          rw [h, map_zero]
      map_mul' := by
        intro x y
        let u : ↥e.ker := diff x
        let v : ↥e.ker := diff y
        let y₂ : ↥e.E := y.val.2
        let left : ↥e.ker :=
          ⟨x.val.1 * v.val, e.ker.mul_mem_left x.val.1 v.property⟩
        let right : ↥e.ker :=
          ⟨u.val * y₂, e.ker.mul_mem_right y₂ u.property⟩
        have hdiff : diff (x * y) = left + right := by
          apply Subtype.ext
          change x.val.1 * y.val.1 -
              (show ↥e.E from x.val.2) * (show ↥e.E from y.val.2) =
            x.val.1 * (y.val.1 - (show ↥e.E from y.val.2)) +
              (x.val.1 - (show ↥e.E from x.val.2)) *
                (show ↥e.E from y.val.2)
          ring
        apply TrivSqZeroExt.ext
        · exact map_mul (e.baerFiberProj e.neg) x y
        · change e.kerIso (diff (x * y)) =
            (e.baerFiberProj e.neg x) • e.kerIso (diff y) +
              (MulOpposite.op (e.baerFiberProj e.neg y)) • e.kerIso (diff x)
          rw [op_smul_eq, hdiff, map_add]
          have hleft : e.kerIso left =
              (e.baerFiberProj e.neg x) • e.kerIso v :=
            mul_frame x.val.1 (e.baerFiberProj e.neg x) rfl v left.property
          have hright : e.kerIso right =
              (e.baerFiberProj e.neg y) • e.kerIso u := by
            have hsub : right =
                (⟨y₂ * u.val, e.ker.mul_mem_left y₂ u.property⟩ : ↥e.ker) := by
              apply Subtype.ext
              exact mul_comm _ _
            rw [hsub]
            have hyproj : e.proj.hom y₂ =
                e.baerFiberProj e.neg y := y.property.symm
            exact mul_frame y₂ (e.baerFiberProj e.neg y) hyproj u _
          rw [hleft, hright]
      commutes' := by
        intro r
        apply TrivSqZeroExt.ext
        · exact (e.baerFiberProj e.neg).commutes r
        · change e.kerIso (diff (algebraMap k ↥(e.baerFiber e.neg) r)) = 0
          have h : diff (algebraMap k ↥(e.baerFiber e.neg) r) = 0 := by
            apply Subtype.ext
            exact sub_self (algebraMap k ↥e.E r)
          rw [h, map_zero] }
  have raw_surjective : Function.Surjective raw := by
    intro y
    obtain ⟨a, ha⟩ := e.proj_surj y.fst
    let x : ↥(e.baerFiber e.neg) :=
      ⟨(a + ι y.snd, a), by
        change e.proj.hom (a + ι y.snd) = e.proj.hom a
        rw [map_add, iota_proj, add_zero]⟩
    refine ⟨x, ?_⟩
    apply TrivSqZeroExt.ext
    · change e.proj.hom (a + ι y.snd) = y.fst
      rw [map_add, iota_proj, add_zero, ha]
    · change e.kerIso (diff x) = y.snd
      have h : diff x = e.kerIso.symm y.snd := by
        apply Subtype.ext
        change (a + ι y.snd) - a = ι y.snd
        exact add_sub_cancel_left a (ι y.snd)
      rw [h, e.kerIso.apply_symm_apply]
  have raw_proj (x : ↥(e.baerFiber e.neg)) :
      split.proj.hom (raw x) = e.baerFiberProj e.neg x :=
    rfl
  have raw_ker : RingHom.ker raw.toRingHom = e.baerIdeal e.neg := by
    ext x
    rw [RingHom.mem_ker]
    constructor
    · intro hx
      have hx0 : e.baerFiberProj e.neg x = 0 := by
        have h := congrArg TrivSqZeroExt.fst hx
        exact h
      have hdiff : e.kerIso (diff x) = 0 := by
        have h := congrArg TrivSqZeroExt.snd hx
        exact h
      let z : ↥(RingHom.ker (e.baerFiberProj e.neg).toRingHom) := ⟨x, hx0⟩
      refine (e.mem_baerIdeal e.neg x).mpr ⟨hx0, ?_⟩
      exact (hsum_diff z).trans hdiff
    · intro hx
      obtain ⟨hx0, hsum0⟩ := (e.mem_baerIdeal e.neg x).mp hx
      let z : ↥(RingHom.ker (e.baerFiberProj e.neg).toRingHom) := ⟨x, hx0⟩
      apply TrivSqZeroExt.ext
      · exact hx0
      · exact (hsum_diff z).symm.trans hsum0
  have raw_frame
      (z : ↥(RingHom.ker (e.baerFiberProj e.neg).toRingHom))
      (h : raw z.val ∈ split.ker) :
      split.kerIso ⟨raw z.val, h⟩ = e.baerFiberKernelSum e.neg z := by
    change e.kerIso (diff z.val) = e.baerFiberKernelSum e.neg z
    exact (hsum_diff z).symm
  exact FramedSquareZeroExtension.Equiv.baerSumRep_of_surjective e e.neg split raw
    raw_surjective raw_ker raw_proj raw_frame

/-- Adding an extension to the left of its negated framing is also equivalent
to the split extension. -/
theorem FramedSquareZeroExtension.Equiv.neg_baerSumRep
    {S : CommAlgCat.{u} k} {M : ModuleCat.{u} ↥S}
    (e : FramedSquareZeroExtension S M) :
    FramedSquareZeroExtension.Equiv (e.neg.baerSumRep e) (FramedSquareZeroExtension.split S M) :=
  (FramedSquareZeroExtension.setoid S M).iseqv.trans
    (FramedSquareZeroExtension.Equiv.baerSumRep_comm e.neg e)
    (FramedSquareZeroExtension.Equiv.baerSumRep_neg e)

/-- The negated framing is a right inverse for Baer addition on classes. -/
theorem exalcommAdd_neg_right (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (x : Exalcomm S M) :
    exalcommAdd S M x (exalcommNeg S M x) =
      Quotient.mk' (FramedSquareZeroExtension.split S M) := by
  refine Quotient.inductionOn x ?_
  intro e
  change Quotient.mk' (e.baerSumRep e.neg) =
    Quotient.mk' (FramedSquareZeroExtension.split S M)
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.baerSumRep_neg e)

/-- The negated framing is a left inverse for Baer addition on classes. -/
theorem exalcommAdd_neg_left (S : CommAlgCat.{u} k)
    (M : ModuleCat.{u} ↥S) (x : Exalcomm S M) :
    exalcommAdd S M (exalcommNeg S M x) x =
      Quotient.mk' (FramedSquareZeroExtension.split S M) := by
  refine Quotient.inductionOn x ?_
  intro e
  change Quotient.mk' (e.neg.baerSumRep e) =
    Quotient.mk' (FramedSquareZeroExtension.split S M)
  exact Quotient.sound (FramedSquareZeroExtension.Equiv.neg_baerSumRep e)

end CommAlgCat
