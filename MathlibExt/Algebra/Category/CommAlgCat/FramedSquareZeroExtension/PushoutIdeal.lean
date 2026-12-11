/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.PushoutRing
public import Mathlib.RingTheory.Ideal.Quotient.Operations

/-!
# The relation ideal for change of square-zero coefficients

For an S-linear map φ : M→N, the coefficient pushout is the quotient of
`TrivSqZeroExt E N` by the graph relation `(i, -φ(kerIso i))`. Equivalently,
an ambient element lies in this ideal precisely when its projection to S
vanishes and its total kernel coordinate `φ(kerIso i) + n` vanishes.

The multiplication law on kernel coordinates proves that this additive
relation is an actual ring ideal. The original projection descends to a
surjective k-algebra map, and the original kernel inclusion is identified
with the new coefficient inclusion under φ.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
variable {M N : ModuleCat.{u} ↥S}

/-- The ideal of ambient kernel elements whose total coefficient vanishes. -/
def pushoutIdeal (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : Ideal ↥(e.pushoutAmbient N) where
  carrier := {x | ∃ hx : (e.pushoutAmbientProj N).hom x = 0,
    e.pushoutAmbientKernelSum φ ⟨x, hx⟩ = 0}
  zero_mem' := ⟨map_zero _, by
    change e.pushoutAmbientKernelSum φ 0 = 0
    exact map_zero _⟩
  add_mem' := by
    rintro x y ⟨hx, hsumx⟩ ⟨hy, hsumy⟩
    refine ⟨by rw [map_add, hx, hy, add_zero], ?_⟩
    change e.pushoutAmbientKernelSum φ
      ((⟨x, hx⟩ : ↥(RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom)) +
        ⟨y, hy⟩) = 0
    rw [map_add, hsumx, hsumy, add_zero]
  smul_mem' := by
    rintro a x ⟨hx, hsum⟩
    refine ⟨by rw [smul_eq_mul, map_mul, hx, mul_zero], ?_⟩
    change e.pushoutAmbientKernelSum φ
      ⟨a * x, e.pushoutAmbient_mul_kernel_mem N a ⟨x, hx⟩⟩ = 0
    rw [e.pushoutAmbientKernelSum_mul φ a ⟨x, hx⟩, hsum, smul_zero]

/-- Membership is the simultaneous vanishing of the base and total coefficient. -/
@[simp]
theorem mem_pushoutIdeal (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    x ∈ e.pushoutIdeal φ ↔
      ∃ hx : (e.pushoutAmbientProj N).hom x = 0,
        e.pushoutAmbientKernelSum φ ⟨x, hx⟩ = 0 := Iff.rfl

/-- In literal coordinates, the relation is φ of the original frame plus the new coordinate. -/
theorem mem_pushoutIdeal_iff (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    x ∈ e.pushoutIdeal φ ↔
      ∃ hx : x.fst ∈ e.ker, φ (e.kerIso ⟨x.fst, hx⟩) + x.snd = 0 := by
  constructor
  · rintro ⟨hx, hsum⟩
    have hi : x.fst ∈ e.ker := by rw [e.ker_eq]; exact hx
    exact ⟨hi, hsum⟩
  · rintro ⟨hi, hsum⟩
    have hx : (e.pushoutAmbientProj N).hom x = 0 := by
      change e.proj.hom x.fst = 0
      exact RingHom.mem_ker.mp (e.ker_eq ▸ hi)
    exact ⟨hx, hsum⟩

/-- The relation ideal is contained in the kernel of the projection to S. -/
theorem pushoutIdeal_le_ker (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    e.pushoutIdeal φ ≤ RingHom.ker (e.pushoutAmbientProj N).hom.toRingHom := by
  rintro x ⟨hx, _⟩
  exact hx

/-- Each graph element `(i, -φ(kerIso i))` belongs to the relation ideal. -/
theorem pushoutGraph_mem (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (i : ↥e.ker) :
    (((i.val, -φ (e.kerIso i)) : ↥(e.pushoutAmbient N))) ∈ e.pushoutIdeal φ := by
  apply (e.mem_pushoutIdeal_iff φ _).mpr
  exact ⟨i.property, add_neg_cancel _⟩

/-- Every relation element is an actual graph element of the original framed kernel. -/
theorem mem_pushoutIdeal_iff_graph (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    x ∈ e.pushoutIdeal φ ↔
      ∃ i : ↥e.ker, x = ((i.val, -φ (e.kerIso i)) : ↥(e.pushoutAmbient N)) := by
  constructor
  · intro hx
    obtain ⟨hi, hsum⟩ := (e.mem_pushoutIdeal_iff φ x).mp hx
    let i : ↥e.ker := ⟨x.fst, hi⟩
    have hn : x.snd = -φ (e.kerIso i) := by
      calc
        x.snd = -φ (e.kerIso i) + (φ (e.kerIso i) + x.snd) := by
          rw [← add_assoc, neg_add_cancel, zero_add]
        _ = -φ (e.kerIso i) + 0 := congrArg (fun n => -φ (e.kerIso i) + n) hsum
        _ = -φ (e.kerIso i) := add_zero _
    refine ⟨i, ?_⟩
    apply TrivSqZeroExt.ext
    · rfl
    · exact hn
  · rintro ⟨i, rfl⟩
    exact e.pushoutGraph_mem φ i

/-- The coefficient-pushout algebra is the native quotient by the graph ideal. -/
def pushoutQuotient (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : CommAlgCat.{u} k :=
  CommAlgCat.of k (↥(e.pushoutAmbient N) ⧸ e.pushoutIdeal φ)

/-- The ambient algebra maps to the coefficient-pushout quotient. -/
def pushoutQuotientMk (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    e.pushoutAmbient N ⟶ e.pushoutQuotient φ := by
  letI : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  letI : Algebra k ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).algebra
  exact CommAlgCat.ofHom (X := ↥(e.pushoutAmbient N)) (Y := ↥(e.pushoutQuotient φ))
    (Ideal.Quotient.mkₐ (A := ↥(e.pushoutAmbient N)) k (e.pushoutIdeal φ))

/-- The quotient map is the literal native quotient map. -/
@[simp]
theorem pushoutQuotientMk_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutQuotientMk φ).hom x = Ideal.Quotient.mk (e.pushoutIdeal φ) x := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  let : Algebra k ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).algebra
  exact congrFun
    (Ideal.Quotient.mkₐ_eq_mk (A := ↥(e.pushoutAmbient N)) k (e.pushoutIdeal φ)) x

/-- Every element of the quotient has an actual ambient representative. -/
theorem pushoutQuotientMk_surjective (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    Function.Surjective (e.pushoutQuotientMk φ).hom := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  let : Algebra k ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).algebra
  exact Ideal.Quotient.mkₐ_surjective (A := ↥(e.pushoutAmbient N)) k (e.pushoutIdeal φ)

/-- A representative vanishes in the quotient precisely when it lies in the relation ideal. -/
@[simp]
theorem pushoutQuotientMk_eq_zero_iff (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutQuotientMk φ).hom x = 0 ↔ x ∈ e.pushoutIdeal φ := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  have hmk := e.pushoutQuotientMk_apply φ x
  have hzero := Ideal.Quotient.eq_zero_iff_mem
    (R := ↥(e.pushoutAmbient N)) (I := e.pushoutIdeal φ) (a := x)
  exact ⟨fun hx => hzero.mp (hmk.symm.trans hx), fun hx => hmk.trans (hzero.mpr hx)⟩

/-- The original projection descends since every relation has zero base coordinate. -/
def pushoutQuotientProj (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : e.pushoutQuotient φ ⟶ S := by
  letI : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  letI : Algebra k ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).algebra
  exact CommAlgCat.ofHom (X := ↥(e.pushoutQuotient φ)) (Y := ↥S)
    (Ideal.Quotient.liftₐ (A := ↥(e.pushoutAmbient N)) (e.pushoutIdeal φ)
      (e.pushoutAmbientProj N).hom (fun x hx =>
        show (e.pushoutAmbientProj N).hom x = 0 from e.pushoutIdeal_le_ker φ hx))

/-- The descended projection evaluates on representatives using the ambient projection. -/
@[simp]
theorem pushoutQuotientProj_mk (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutQuotientProj φ).hom ((e.pushoutQuotientMk φ).hom x) =
      (e.pushoutAmbientProj N).hom x := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  let : Algebra k ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).algebra
  exact AlgHom.congr_fun (Ideal.Quotient.liftₐ_comp (A := ↥(e.pushoutAmbient N))
    (e.pushoutIdeal φ) (e.pushoutAmbientProj N).hom (fun y hy =>
      show (e.pushoutAmbientProj N).hom y = 0 from e.pushoutIdeal_le_ker φ hy)) x

/-- The coefficient-pushout projection is surjective. -/
theorem pushoutQuotientProj_surjective (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    Function.Surjective (e.pushoutQuotientProj φ).hom := by
  intro s
  obtain ⟨x, hx⟩ := e.pushoutAmbientProj_surjective N s
  exact ⟨(e.pushoutQuotientMk φ).hom x, (e.pushoutQuotientProj_mk φ x).trans hx⟩

/-- The original extension maps to its coefficient-pushout algebra. -/
def pushoutInl (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) : e.E ⟶ e.pushoutQuotient φ :=
  e.pushoutAmbientInl N ≫ e.pushoutQuotientMk φ

/-- The source inclusion is represented by its first ambient coordinate. -/
@[simp]
theorem pushoutInl_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (a : ↥e.E) :
    (e.pushoutInl φ).hom a =
      (e.pushoutQuotientMk φ).hom (TrivSqZeroExt.inl a) := rfl

/-- The source inclusion commutes with the two projections to S. -/
@[simp]
theorem pushoutInl_proj (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    e.pushoutInl φ ≫ e.pushoutQuotientProj φ = e.proj := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  calc
    (e.pushoutQuotientProj φ).hom ((e.pushoutInl φ).hom a) =
        (e.pushoutAmbientProj N).hom ((e.pushoutAmbientInl N).hom a) :=
      e.pushoutQuotientProj_mk φ ((e.pushoutAmbientInl N).hom a)
    _ = e.proj.hom a := rfl

/-- Coefficients map k-linearly into the quotient through their second ambient coordinate. -/
def pushoutInr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) :
    letI := pushoutBaseModule N
    N.carrier →ₗ[k] ↥(e.pushoutQuotient φ) := by
  letI := pushoutBaseModule N
  exact (e.pushoutQuotientMk φ).hom.toLinearMap.comp (e.pushoutAmbientInr N)

/-- The new coefficient inclusion is represented by the pure coefficient element. -/
@[simp]
theorem pushoutInr_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    e.pushoutInr φ n = (e.pushoutQuotientMk φ).hom (TrivSqZeroExt.inr n) := rfl

/-- Every new coefficient lies in the descended projection kernel. -/
@[simp]
theorem pushoutInr_proj (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (n : N.carrier) :
    (e.pushoutQuotientProj φ).hom (e.pushoutInr φ n) = 0 := by
  change (e.pushoutQuotientProj φ).hom
    ((e.pushoutQuotientMk φ).hom (e.pushoutAmbientInr N n)) = 0
  rw [e.pushoutQuotientProj_mk]
  change e.proj.hom 0 = 0
  exact map_zero _

/-- The original framed kernel maps to the new coefficient inclusion under φ. -/
theorem pushoutInl_kernel (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (i : ↥e.ker) :
    (e.pushoutInl φ).hom i.val = e.pushoutInr φ (φ (e.kerIso i)) := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  let u : ↥(e.pushoutAmbient N) := (e.pushoutAmbientInl N).hom i.val
  let v : ↥(e.pushoutAmbient N) := e.pushoutAmbientInr N (φ (e.kerIso i))
  let g : ↥(e.pushoutAmbient N) := (i.val, -φ (e.kerIso i))
  have hg : g ∈ e.pushoutIdeal φ := e.pushoutGraph_mem φ i
  have hrel : u - v = g := by
    apply TrivSqZeroExt.ext
    · change i.val - 0 = i.val
      exact sub_zero _
    · change 0 - φ (e.kerIso i) = -φ (e.kerIso i)
      exact zero_sub _
  have hzero : (e.pushoutQuotientMk φ).hom (u - v) = 0 :=
    (e.pushoutQuotientMk_eq_zero_iff φ (u - v)).mpr (hrel.symm ▸ hg)
  have hdiff : (e.pushoutQuotientMk φ).hom u - (e.pushoutQuotientMk φ).hom v = 0 :=
    ((e.pushoutQuotientMk φ).hom.map_sub u v).symm.trans hzero
  exact sub_eq_zero.mp hdiff

/-- A quotient element is the sum of its source and coefficient coordinates. -/
theorem pushoutQuotientMk_eq_inl_add_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutQuotientMk φ).hom x =
      (e.pushoutInl φ).hom x.fst + e.pushoutInr φ x.snd := by
  let : CommRing ↥(e.pushoutAmbient N) := (e.pushoutAmbient N).commRing
  let u : ↥(e.pushoutAmbient N) := (e.pushoutAmbientInl N).hom x.fst
  let v : ↥(e.pushoutAmbient N) := e.pushoutAmbientInr N x.snd
  have hx : x = u + v := by
    apply TrivSqZeroExt.ext
    · change x.fst = x.fst + 0
      exact (add_zero _).symm
    · change x.snd = 0 + x.snd
      exact (zero_add _).symm
  calc
    (e.pushoutQuotientMk φ).hom x = (e.pushoutQuotientMk φ).hom (u + v) :=
      congrArg (e.pushoutQuotientMk φ).hom hx
    _ = (e.pushoutQuotientMk φ).hom u + (e.pushoutQuotientMk φ).hom v :=
      (e.pushoutQuotientMk φ).hom.map_add u v
    _ = (e.pushoutInl φ).hom x.fst + e.pushoutInr φ x.snd := rfl

end CommAlgCat.FramedSquareZeroExtension
