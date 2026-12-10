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

public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Pushout
public import MathlibExt.Algebra.Category.CommAlgCat.FramedSquareZeroExtension.Splitting

/-!
# The universal map of a coefficient pushout

An extension map over a composite coefficient map determines a map out of the
coefficient pushout. The extending-algebra map and the inverse target framing
give a native trivial square-zero algebra lift. Its values on the kernel
relations vanish, so it descends to the actual quotient. Kernel framings prove
that this descended map is relative over the remaining coefficient map.

The quotient inclusions determine every such map uniquely. At the identity
target coefficient map this gives the universal property in framed maps.
-/

@[expose] public section
noncomputable section
set_option autoImplicit false

open CategoryTheory

universe v u

namespace CommAlgCat.FramedSquareZeroExtension

variable {k : Type v} [CommRing k] {S : CommAlgCat.{u} k}
  {M N P : ModuleCat.{u} ↥S}

namespace RelativeHom

/-- A relative map sends a kernel element to the target inverse framing of
its prescribed coefficient image. -/
theorem map_kernel_eq_framingInclusion
    {χ : M.carrier →ₗ[↥S] P.carrier}
    {e : FramedSquareZeroExtension S M} {f : FramedSquareZeroExtension S P}
    (r : RelativeHom χ e f) (x : ↥e.ker) :
    r.hom x.val = f.framingInclusion (χ (e.kerIso x)) := by
  simpa only [e.kerIso.symm_apply_apply, framingInclusion_apply] using
    r.map_kerIso_symm (e.kerIso x)

end RelativeHom

/-- The inverse kernel framing takes every coefficient to a projection-kernel value. -/
@[simp]
theorem proj_framingInclusion (f : FramedSquareZeroExtension S P) (p : P.carrier) :
    f.proj.hom (f.framingInclusion p) = 0 :=
  RingHom.mem_ker.mp (f.ker_eq ▸ (f.kerIso.symm p).property)

/-- The coefficient map followed by the target inverse framing, linear over
the ground ring through the restricted base action. -/
def pushoutTargetInclusion (f : FramedSquareZeroExtension S P)
    (ψ : N.carrier →ₗ[↥S] P.carrier) :
    letI : Module k N.carrier := Module.compHom N.carrier (algebraMap k ↥S)
    letI : Module k P.carrier := Module.compHom P.carrier (algebraMap k ↥S)
    N.carrier →ₗ[k] ↥f.E := by
  letI : Module k N.carrier := Module.compHom N.carrier (algebraMap k ↥S)
  letI : Module k P.carrier := Module.compHom P.carrier (algebraMap k ↥S)
  letI : IsScalarTower k ↥S N.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  letI : IsScalarTower k ↥S P.carrier :=
    IsScalarTower.of_algebraMap_smul fun _ _ => rfl
  exact f.framingInclusion.comp (ψ.restrictScalars k)

theorem pushoutTargetInclusion_smul
    {φ : M.carrier →ₗ[↥S] N.carrier} {ψ : N.carrier →ₗ[↥S] P.carrier}
    {e : FramedSquareZeroExtension S M} {f : FramedSquareZeroExtension S P}
    (r : RelativeHom (ψ.comp φ) e f) (a : ↥e.E) (n : N.carrier) :
    pushoutTargetInclusion f ψ (e.proj.hom a • n) = r.hom a * pushoutTargetInclusion f ψ n := by
  letI := f.kerMod
  change (f.kerIso.symm (ψ (e.proj.hom a • n))).val =
    r.hom a * (f.kerIso.symm (ψ n)).val
  rw [ψ.map_smul, f.kerIso.symm.map_smul]
  exact f.smul_eq_lift_mul (e.proj.hom a) (f.kerIso.symm (ψ n)) (r.hom a)
    (r.map_proj a)

def pushoutLift (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    e.pushoutAmbient N ⟶ f.E := by
  letI := pushoutBaseModule N
  letI := e.pushoutModule N
  letI := e.pushoutOppositeModule N
  letI := e.pushoutCentralScalar N
  letI := e.pushoutScalarTower N
  letI := e.pushoutOppositeScalarTower N
  exact CommAlgCat.ofHom
    (TrivSqZeroExt.lift r.hom.hom (pushoutTargetInclusion f ψ)
      (fun n m => f.framingInclusion_mul (ψ n) (ψ m))
      (fun a n => pushoutTargetInclusion_smul r a n)
      (fun a n => by
        change pushoutTargetInclusion f ψ (e.proj.hom a • n) =
          pushoutTargetInclusion f ψ n * r.hom a
        rw [pushoutTargetInclusion_smul r a n, mul_comm]))

theorem pushoutLift_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (x : ↥(e.pushoutAmbient N)) :
    (pushoutLift e φ ψ r).hom x = r.hom x.fst + f.framingInclusion (ψ x.snd) := rfl

theorem pushoutLift_eq_zero (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (x : ↥(e.pushoutAmbient N)) (hx : x ∈ e.pushoutIdeal φ) :
    (pushoutLift e φ ψ r).hom x = 0 := by
  obtain ⟨hi, hsum⟩ := (e.mem_pushoutIdeal_iff φ x).mp hx
  rw [pushoutLift_apply, r.map_kernel_eq_framingInclusion ⟨x.fst, hi⟩]
  change f.framingInclusion (ψ (φ (e.kerIso ⟨x.fst, hi⟩))) +
    f.framingInclusion (ψ x.snd) = 0
  rw [← map_add, ← ψ.map_add, hsum, map_zero, map_zero]

def pushoutDescAlgebra (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    e.pushoutQuotient φ ⟶ f.E :=
  CommAlgCat.ofHom (Ideal.Quotient.liftₐ (e.pushoutIdeal φ)
    (pushoutLift e φ ψ r).hom (pushoutLift_eq_zero e φ ψ r))

theorem pushoutDescAlgebra_mk (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (x : ↥(e.pushoutAmbient N)) :
    (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) =
      r.hom x.fst + f.framingInclusion (ψ x.snd) := rfl

theorem pushoutDescAlgebra_inl (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (a : ↥e.E) :
    (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutInl φ).hom a) = r.hom a := by
  let x : ↥(e.pushoutAmbient N) := (e.pushoutAmbientInl N).hom a
  have hx : (e.pushoutInl φ).hom a = (e.pushoutQuotientMk φ).hom x := rfl
  have hdesc := pushoutDescAlgebra_mk e φ ψ r x
  change (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) =
    r.hom a + f.framingInclusion (ψ (0 : N.carrier)) at hdesc
  calc
    _ = (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) :=
      congrArg (pushoutDescAlgebra e φ ψ r).hom hx
    _ = r.hom a + f.framingInclusion (ψ (0 : N.carrier)) := hdesc
    _ = r.hom a := by rw [map_zero, map_zero, add_zero]

theorem pushoutDescAlgebra_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (n : N.carrier) :
    (pushoutDescAlgebra e φ ψ r).hom (e.pushoutInr φ n) =
      f.framingInclusion (ψ n) := by
  let x : ↥(e.pushoutAmbient N) := e.pushoutAmbientInr N n
  have hx : e.pushoutInr φ n = (e.pushoutQuotientMk φ).hom x := rfl
  have hdesc := pushoutDescAlgebra_mk e φ ψ r x
  change (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) =
    r.hom (0 : ↥e.E) + f.framingInclusion (ψ n) at hdesc
  calc
    _ = (pushoutDescAlgebra e φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) :=
      congrArg (pushoutDescAlgebra e φ ψ r).hom hx
    _ = r.hom (0 : ↥e.E) + f.framingInclusion (ψ n) := hdesc
    _ = f.framingInclusion (ψ n) := by rw [map_zero, zero_add]

theorem pushoutDescAlgebra_proj (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    pushoutDescAlgebra e φ ψ r ≫ f.proj = e.pushoutQuotientProj φ := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro q
  obtain ⟨x, rfl⟩ := e.pushoutQuotientMk_surjective φ q
  change f.proj.hom ((pushoutDescAlgebra e φ ψ r).hom
    ((e.pushoutQuotientMk φ).hom x)) =
      (e.pushoutQuotientProj φ).hom ((e.pushoutQuotientMk φ).hom x)
  rw [pushoutDescAlgebra_mk, e.pushoutQuotientProj_mk, e.pushoutAmbientProj_apply,
    map_add, r.map_proj, proj_framingInclusion, add_zero]

/-- An actual extension map over `ψ ∘ φ` descends to an extension map over `ψ`
from the coefficient pushout along `φ`. -/
def pushoutDescRelative (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    RelativeHom ψ (e.pushout φ) f where
  hom := pushoutDescAlgebra e φ ψ r
  comm := pushoutDescAlgebra_proj e φ ψ r
  frame x hx := by
    have hval : (pushoutDescAlgebra e φ ψ r).hom x.val =
        (f.kerIso.symm (ψ ((e.pushout φ).kerIso x))).val := by
      calc
        (pushoutDescAlgebra e φ ψ r).hom x.val =
            (pushoutDescAlgebra e φ ψ r).hom
              (e.pushoutInr φ ((e.pushout φ).kerIso x)) :=
          congrArg (pushoutDescAlgebra e φ ψ r).hom (e.pushout_kernel_eq_inr φ x)
        _ = f.framingInclusion (ψ ((e.pushout φ).kerIso x)) :=
          pushoutDescAlgebra_inr e φ ψ r _
        _ = (f.kerIso.symm (ψ ((e.pushout φ).kerIso x))).val := rfl
    have hkernel :
        (⟨(pushoutDescAlgebra e φ ψ r).hom x.val, hx⟩ : ↥f.ker) =
          f.kerIso.symm (ψ ((e.pushout φ).kerIso x)) := Subtype.ext hval
    change f.kerIso ⟨(pushoutDescAlgebra e φ ψ r).hom x.val, hx⟩ =
      ψ ((e.pushout φ).kerIso x)
    rw [hkernel, f.kerIso.apply_symm_apply]

/-- The descended relative map has the actual lift formula on quotient representatives. -/
@[simp]
theorem pushoutDescRelative_mk (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutDescRelative φ ψ r).hom ((e.pushoutQuotientMk φ).hom x) =
      r.hom x.fst + f.framingInclusion (ψ x.snd) := rfl

/-- The descended map restricts to the original extending-algebra map. -/
@[simp]
theorem pushoutDescRelative_inl (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (a : ↥e.E) :
    (e.pushoutDescRelative φ ψ r).hom ((e.pushoutRelativeHom φ).hom a) = r.hom a :=
  pushoutDescAlgebra_inl e φ ψ r a

/-- The descended map sends a new coefficient to its target framed image under `ψ`. -/
@[simp]
theorem pushoutDescRelative_inr (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (n : N.carrier) :
    (e.pushoutDescRelative φ ψ r).hom (e.pushoutInr φ n) =
      f.framingInclusion (ψ n) :=
  pushoutDescAlgebra_inr e φ ψ r n

/-- The original relative map is the canonical pushout map followed by its descent,
as an equality of actual extending-algebra maps. -/
theorem pushoutDescRelative_comp_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    (e.pushoutRelativeHom φ).hom ≫ (e.pushoutDescRelative φ ψ r).hom = r.hom := by
  apply CommAlgCat.hom_ext
  apply AlgHom.ext
  intro a
  exact e.pushoutDescRelative_inl φ ψ r a

/-- The factorization holds as an equality of relative extension maps. -/
theorem pushoutDescRelative_comp (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f) :
    (e.pushoutRelativeHom φ).comp (e.pushoutDescRelative φ ψ r) = r := by
  apply RelativeHom.ext
  exact e.pushoutDescRelative_comp_hom φ ψ r

namespace RelativeHom

/-- Every relative map out of a coefficient pushout has the prescribed value
on a pure new coefficient. -/
@[simp]
theorem pushoutInr_apply
    {e : FramedSquareZeroExtension S M} {φ : M.carrier →ₗ[↥S] N.carrier}
    {ψ : N.carrier →ₗ[↥S] P.carrier} {f : FramedSquareZeroExtension S P}
    (g : RelativeHom ψ (e.pushout φ) f) (n : N.carrier) :
    g.hom (e.pushoutInr φ n) = f.framingInclusion (ψ n) := by
  rw [← e.pushout_kerIso_symm_val φ n]
  exact g.map_kerIso_symm n

end RelativeHom

/-- A relative map out of the coefficient pushout is determined by its restriction
to the original extending algebra. Its coefficient values are fixed by the framing. -/
theorem pushoutRelativeHom_ext (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} {g h : RelativeHom ψ (e.pushout φ) f}
    (hcomp : (e.pushoutRelativeHom φ).hom ≫ g.hom =
      (e.pushoutRelativeHom φ).hom ≫ h.hom) : g = h := by
  apply RelativeHom.ext
  apply CommAlgCat.hom_ext
  let g₀ : ↥(e.pushoutQuotient φ) →ₐ[k] ↥f.E := g.hom.hom
  let h₀ : ↥(e.pushoutQuotient φ) →ₐ[k] ↥f.E := h.hom.hom
  suffices hgh : g₀ = h₀ from hgh
  apply AlgHom.ext
  intro q
  obtain ⟨x, hx⟩ := e.pushoutQuotientMk_surjective φ q
  let x₀ : TrivSqZeroExt ↥e.E N.carrier := x
  have hvalue := congrArg (fun F : e.E ⟶ f.E => F.hom x₀.fst) hcomp
  change g₀ ((e.pushoutInl φ).hom x₀.fst) =
    h₀ ((e.pushoutInl φ).hom x₀.fst) at hvalue
  have hcoords : (e.pushoutQuotientMk φ).hom x =
      (e.pushoutInl φ).hom x₀.fst + e.pushoutInr φ x₀.snd :=
    e.pushoutQuotientMk_eq_inl_add_inr φ x
  have hg : g₀ (e.pushoutInr φ x₀.snd) = f.framingInclusion (ψ x₀.snd) :=
    g.pushoutInr_apply x₀.snd
  have hh : h₀ (e.pushoutInr φ x₀.snd) = f.framingInclusion (ψ x₀.snd) :=
    h.pushoutInr_apply x₀.snd
  calc
    g₀ q = g₀ ((e.pushoutQuotientMk φ).hom x) := congrArg g₀ hx.symm
    _ = g₀ ((e.pushoutInl φ).hom x₀.fst) + g₀ (e.pushoutInr φ x₀.snd) :=
      (congrArg g₀ hcoords).trans (g₀.map_add _ _)
    _ = h₀ ((e.pushoutInl φ).hom x₀.fst) + h₀ (e.pushoutInr φ x₀.snd) :=
      congrArg₂ (fun a b : ↥f.E => a + b) hvalue (hg.trans hh.symm)
    _ = h₀ ((e.pushoutQuotientMk φ).hom x) :=
      ((congrArg h₀ hcoords).trans (h₀.map_add _ _)).symm
    _ = h₀ q := congrArg h₀ hx

/-- Any relative map satisfying the actual factorization equation is the descended map. -/
theorem pushoutDescRelative_unique (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    {f : FramedSquareZeroExtension S P} (r : RelativeHom (ψ.comp φ) e f)
    (g : RelativeHom ψ (e.pushout φ) f)
    (hcomp : (e.pushoutRelativeHom φ).hom ≫ g.hom = r.hom) :
    g = e.pushoutDescRelative φ ψ r := by
  apply pushoutRelativeHom_ext e φ ψ
  exact hcomp.trans (e.pushoutDescRelative_comp_hom φ ψ r).symm

/-- The universal property over a further arbitrary coefficient map is a genuine
equivalence of relative-map types, with inverse given by quotient descent. -/
def pushoutRelativeHomEquiv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    (f : FramedSquareZeroExtension S P) :
    RelativeHom ψ (e.pushout φ) f ≃ RelativeHom (ψ.comp φ) e f where
  toFun g := (e.pushoutRelativeHom φ).comp g
  invFun r := e.pushoutDescRelative φ ψ r
  left_inv g := by
    apply pushoutRelativeHom_ext e φ ψ
    exact e.pushoutDescRelative_comp_hom φ ψ ((e.pushoutRelativeHom φ).comp g)
  right_inv r := e.pushoutDescRelative_comp φ ψ r

/-- Restriction along the canonical map is the forward universal equivalence. -/
@[simp]
theorem pushoutRelativeHomEquiv_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    (f : FramedSquareZeroExtension S P) (g : RelativeHom ψ (e.pushout φ) f) :
    e.pushoutRelativeHomEquiv φ ψ f g = (e.pushoutRelativeHom φ).comp g := rfl

/-- Quotient descent is the inverse universal equivalence. -/
@[simp]
theorem pushoutRelativeHomEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (ψ : N.carrier →ₗ[↥S] P.carrier)
    (f : FramedSquareZeroExtension S P) (r : RelativeHom (ψ.comp φ) e f) :
    (e.pushoutRelativeHomEquiv φ ψ f).symm r = e.pushoutDescRelative φ ψ r := rfl

/-- A relative map over `φ` gives a framed map out of the pushout along `φ`. -/
def pushoutDesc (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e f) : Hom (e.pushout φ) f :=
  (e.pushoutDescRelative φ (LinearMap.id : N.carrier →ₗ[↥S] N.carrier) r).toHom

/-- The framed factor has the same actual quotient-pair formula. -/
@[simp]
theorem pushoutDesc_mk (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e f) (x : ↥(e.pushoutAmbient N)) :
    (e.pushoutDesc φ r).hom ((e.pushoutQuotientMk φ).hom x) =
      r.hom x.fst + f.framingInclusion x.snd := rfl

/-- The framed factor restricts to the given relative algebra map. -/
theorem pushoutDesc_comp_hom (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e f) :
    (e.pushoutRelativeHom φ).hom ≫ (e.pushoutDesc φ r).hom = r.hom :=
  e.pushoutDescRelative_comp_hom φ (LinearMap.id : N.carrier →ₗ[↥S] N.carrier) r

/-- The framed factorization retains the actual relative map. -/
theorem pushoutDesc_comp (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e f) :
    (e.pushoutRelativeHom φ).comp (RelativeHom.ofHom (e.pushoutDesc φ r)) = r := by
  simpa only [pushoutDesc, RelativeHom.ofHom_toHom] using
    e.pushoutDescRelative_comp φ (LinearMap.id : N.carrier →ₗ[↥S] N.carrier) r

/-- A framed map out of the coefficient pushout is determined by its original
extending-algebra restriction. -/
theorem pushoutHom_ext (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    {g h : Hom (e.pushout φ) f}
    (hcomp : (e.pushoutRelativeHom φ).hom ≫ g.hom =
      (e.pushoutRelativeHom φ).hom ≫ h.hom) : g = h := by
  apply Hom.ext
  have heq := pushoutRelativeHom_ext e φ
    (LinearMap.id : N.carrier →ₗ[↥S] N.carrier)
    (g := RelativeHom.ofHom g) (h := RelativeHom.ofHom h) hcomp
  exact congrArg RelativeHom.hom heq

/-- Any framed map satisfying the actual factorization equation is the universal factor. -/
theorem pushoutDesc_unique (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) {f : FramedSquareZeroExtension S N}
    (r : RelativeHom φ e f) (g : Hom (e.pushout φ) f)
    (hcomp : (e.pushoutRelativeHom φ).hom ≫ g.hom = r.hom) :
    g = e.pushoutDesc φ r := by
  apply pushoutHom_ext e φ
  exact hcomp.trans (e.pushoutDesc_comp_hom φ r).symm

/-- Framed maps out of the coefficient pushout correspond uniquely to relative
maps over its coefficient map. -/
def pushoutHomEquiv (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (f : FramedSquareZeroExtension S N) :
    Hom (e.pushout φ) f ≃ RelativeHom φ e f :=
  (RelativeHom.equivHom (e.pushout φ) f).symm.trans
    (e.pushoutRelativeHomEquiv φ (LinearMap.id : N.carrier →ₗ[↥S] N.carrier) f)

/-- The framed universal equivalence restricts the algebra map along the canonical map. -/
@[simp]
theorem pushoutHomEquiv_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (f : FramedSquareZeroExtension S N)
    (g : Hom (e.pushout φ) f) :
    e.pushoutHomEquiv φ f g = (e.pushoutRelativeHom φ).comp (RelativeHom.ofHom g) := rfl

/-- The inverse framed universal equivalence is the constructed framed factor. -/
@[simp]
theorem pushoutHomEquiv_symm_apply (e : FramedSquareZeroExtension S M)
    (φ : M.carrier →ₗ[↥S] N.carrier) (f : FramedSquareZeroExtension S N)
    (r : RelativeHom φ e f) :
    (e.pushoutHomEquiv φ f).symm r = e.pushoutDesc φ r := rfl

end CommAlgCat.FramedSquareZeroExtension
