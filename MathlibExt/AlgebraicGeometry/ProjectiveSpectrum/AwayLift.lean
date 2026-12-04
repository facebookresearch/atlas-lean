/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Functor

/-!
# Lifts out of degree-zero homogeneous localizations

Let `𝒜` be an `ℕ`-grading of a commutative ring `A`, let `s ∈ A`, and let `ρ : A → T` be a ring
map with `ρ s` a unit. The lift `A[1/s] → T` of `ρ` restricts to a ring map `A_(s) → T` on the
degree-zero part `A_(s)` of `A[1/s]` (`HomogeneousLocalization.Away.lift`). This file records its
compatibilities, and that the resulting `T`-point of `Proj 𝒜` does not depend on the standard open
used to write it.

## Main definitions and results

* `HomogeneousLocalization.Away.lift`: the ring map `A_(s) → T` of a ring map `ρ : A → T` with
  `ρ s` a unit, with its compatibilities (`lift_mk_mul`, `lift_algebraMap`, `lift_congr`,
  `lift_comp_awayMap`, `lift_comp_map`, `comp_lift`).
* `AlgebraicGeometry.Proj.specMap_awayLift_awayι`: the resulting `T`-point of `Proj` does not
  depend on the standard open used.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory HomogeneousLocalization

universe u

section AwayLift

variable {A σ : Type u} [CommRing A] [SetLike σ A] [AddSubgroupClass σ A] (𝒜 : ℕ → σ)
  [GradedRing 𝒜] {T : Type u} [CommRing T]

/-- The ring map `A_(s) → T` induced by a ring map `ρ : A → T` with `ρ s` a unit: the restriction
to the degree-zero part `A_(s)` of the localization `A[1/s]` of the lift `A[1/s] → T` of `ρ`. -/
noncomputable def HomogeneousLocalization.Away.lift (ρ : A →+* T) (s : A) (hs : IsUnit (ρ s)) :
    Away 𝒜 s →+* T :=
  (IsLocalization.Away.lift s hs).comp (algebraMap (Away 𝒜 s) (Localization.Away s))

/-- `HomogeneousLocalization.Away.lift` on the fraction `a / s ^ n`: `ρ s ^ n` times its value is
`ρ a`. -/
lemma HomogeneousLocalization.Away.lift_mk_mul (ρ : A →+* T) {s : A} (hs : IsUnit (ρ s)) {d : ℕ}
    (hd : s ∈ 𝒜 d)
    (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)) :
    ρ s ^ n * Away.lift 𝒜 ρ s hs (Away.mk 𝒜 hd n a ha) = ρ a := by
  rw [Away.lift, RingHom.comp_apply, HomogeneousLocalization.algebraMap_apply, Away.val_mk,
    Localization.mk_eq_mk', IsLocalization.Away.lift]
  have := (IsLocalization.lift_mk'_spec (M := Submonoid.powers s) (S := Localization.Away s)
    (g := ρ) (fun y => ?_) a _ ⟨s ^ n, n, rfl⟩).mp rfl
  · rw [this, map_pow]
  · obtain ⟨_, k, rfl⟩ := y
    simpa using hs.pow k

/-- `HomogeneousLocalization.Away.lift` restricts to `ρ` on the degree-zero part `𝒜 0`. -/
lemma HomogeneousLocalization.Away.lift_algebraMap (ρ : A →+* T) {s : A} (hs : IsUnit (ρ s))
    (c : 𝒜 0) :
    Away.lift 𝒜 ρ s hs (algebraMap (𝒜 0) (Away 𝒜 s) c) = ρ c := by
  rw [Away.lift, RingHom.comp_apply]
  exact IsLocalization.Away.lift_eq s hs (c : A)

/-- `HomogeneousLocalization.Away.lift` depends only on the ring map, not on the unit proof. -/
lemma HomogeneousLocalization.Away.lift_congr {ρ ρ' : A →+* T} (h : ρ = ρ') (s : A)
    (hs : IsUnit (ρ s)) (hs' : IsUnit (ρ' s)) : Away.lift 𝒜 ρ s hs = Away.lift 𝒜 ρ' s hs' := by
  subst h
  rfl

/-- A ring map `ψ : A_(s) → T` with `ρ s ^ n * ψ (a / s ^ n) = ρ a` for all fractions `a / s ^ n` is
`HomogeneousLocalization.Away.lift`. -/
private lemma HomogeneousLocalization.Away.eq_lift_of_mul_pow {ρ : A →+* T} {s : A} {d : ℕ}
    (hd : s ∈ 𝒜 d) (hu : IsUnit (ρ s)) (ψ : Away 𝒜 s →+* T)
    (hψ : ∀ (n : ℕ) (a : A) (ha : a ∈ 𝒜 (n • d)), ρ s ^ n * ψ (Away.mk 𝒜 hd n a ha) = ρ a) :
    ψ = Away.lift 𝒜 ρ s hu := by
  refine RingHom.ext fun y => ?_
  obtain ⟨n, a, ha, rfl⟩ := Away.mk_surjective 𝒜 hd y
  refine (hu.pow n).mul_left_cancel ?_
  rw [hψ, Away.lift_mk_mul]

/-- For homogeneous `f` and `g`, `HomogeneousLocalization.Away.lift` is compatible with the
localization map `awayMap : A_(f) → A_(f g)`. -/
lemma HomogeneousLocalization.Away.lift_comp_awayMap (ρ : A →+* T) {f g x : A} {d e : ℕ}
    (hf : f ∈ 𝒜 d) (hg : g ∈ 𝒜 e) (hx : x = f * g) (hux : IsUnit (ρ x)) (huf : IsUnit (ρ f)) :
    (Away.lift 𝒜 ρ x hux).comp (awayMap 𝒜 hg hx) = Away.lift 𝒜 ρ f huf := by
  refine Away.eq_lift_of_mul_pow 𝒜 hf huf _ fun n a ha => (hux.pow n).mul_left_cancel ?_
  rw [RingHom.comp_apply, awayMap_mk, mul_left_comm (ρ x ^ n) (ρ f ^ n), Away.lift_mk_mul]
  simp only [hx, map_mul, map_pow, mul_pow]
  ring

/-- For homogeneous `s`, `HomogeneousLocalization.Away.lift` is compatible with the map
`Away.map f s : A_(s) → B_(f s)` induced by a graded ring map `f`. -/
lemma HomogeneousLocalization.Away.lift_comp_map {B τ : Type u} [CommRing B] [SetLike τ B]
    [AddSubgroupClass τ B] {ℬ : ℕ → τ} [GradedRing ℬ] (f : 𝒜 →+*ᵍ ℬ) (ρ : B →+* T)
    {s : A} {d : ℕ} (hs : s ∈ 𝒜 d) (hu : IsUnit (ρ (f s))) :
    (Away.lift ℬ ρ (f s) hu).comp (Away.map f s) =
      Away.lift 𝒜 (ρ.comp (f : A →+* B)) s hu := by
  refine Away.eq_lift_of_mul_pow 𝒜 hs hu _ fun n a ha => ?_
  rw [RingHom.comp_apply _ (Away.map f s), Away.map_mk]
  exact Away.lift_mk_mul ℬ ρ hu (f.map_mem hs) n (f a) (f.map_mem ha)

/-- For homogeneous `s`, composing `HomogeneousLocalization.Away.lift` with a ring map `φ` is the
lift of `φ ∘ ρ`. -/
lemma HomogeneousLocalization.Away.comp_lift {T' : Type u} [CommRing T'] (φ : T →+* T')
    (ρ : A →+* T) {s : A} {d : ℕ} (hd : s ∈ 𝒜 d) (hu : IsUnit (ρ s)) :
    φ.comp (Away.lift 𝒜 ρ s hu) = Away.lift 𝒜 (φ.comp ρ) s (hu.map φ) := by
  refine Away.eq_lift_of_mul_pow 𝒜 hd (hu.map φ) _ fun n a ha => ?_
  simpa using congrArg φ (Away.lift_mk_mul 𝒜 ρ hu hd n a ha)

/-- The `T`-point of `Proj 𝒜` given by `ρ` does not depend on the standard open `D₊(s)` used to
write it: for `s`, `s'` of positive degree with `ρ s`, `ρ s'` units, the two composites
`Spec T ⟶ Spec A_(s) ⟶ Proj 𝒜` and `Spec T ⟶ Spec A_(s') ⟶ Proj 𝒜` agree. -/
theorem AlgebraicGeometry.Proj.specMap_awayLift_awayι (ρ : A →+* T) {s s' : A} {i j : ℕ}
    (hs : s ∈ 𝒜 i)
    (hs' : s' ∈ 𝒜 j) (hi : 0 < i) (hj : 0 < j) (hu : IsUnit (ρ s)) (hu' : IsUnit (ρ s')) :
    Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ρ s hu)) ≫ Proj.awayι 𝒜 s hs hi =
      Spec.map (CommRingCat.ofHom (Away.lift 𝒜 ρ s' hu')) ≫ Proj.awayι 𝒜 s' hs' hj := by
  have hx : IsUnit (ρ (s * s')) := by rw [map_mul]; exact hu.mul hu'
  rw [← Away.lift_comp_awayMap 𝒜 ρ hs hs' rfl hx hu,
    ← Away.lift_comp_awayMap 𝒜 ρ hs' hs (mul_comm s s') hx hu', CommRingCat.ofHom_comp,
    CommRingCat.ofHom_comp, Spec.map_comp, Spec.map_comp, Category.assoc, Category.assoc,
    Proj.SpecMap_awayMap_awayι, Proj.SpecMap_awayMap_awayι]
  congr 1
end AwayLift
