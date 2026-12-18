/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Physlib.Mathematics.Calculus.Divergence
public import Physlib.SpaceAndTime.Space.Derivatives.Curl
public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.LinearAlgebra.CrossProduct
import MathlibExt.MeasureTheory.Integral.CurveIntegral.SimplyConnectedPoincare
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# The vorticity equation of an ideal incompressible fluid

The vorticity of an ideal incompressible fluid under a conservative body force obeys a
transport equation free of pressure, and irrotational such flow on a simply connected region is
potential flow with a harmonic potential.

## i. Overview

A velocity `v`, a pressure `p` and a body-force potential `φ`, jointly `C²` on an open region
`U × J` of space and time, satisfy Euler's momentum equation `∂ₜv + (v · ∇)v = -ρ⁻¹ ∇p - ∇φ` and
incompressibility `div v = 0`. Taking the curl of Euler's equation removes the pressure and the
body force, since the curl of a `C²` gradient vanishes, and the time derivative commutes with the
curl, since mixed second derivatives of a `C²` field are symmetric. The vorticity `Ω = curl v`,
computed by `WantedExt.Physics.euclideanCurl` in the standard coordinates of
`EuclideanSpace ℝ (Fin 3)`, then satisfies `∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v`, is divergence-free, and
satisfies the conservation form `∂ₜΩ + curl (Ω × v) = 0`. The proofs compute in components.

If `Ω = 0` and `U` is simply connected, then at each time `t` the `1`-form `y ↦ ⟪v (y, t), ·⟫` is
closed, so it has a potential `Φ` on `U` by the Poincaré lemma on simply connected open sets
(`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`), and
incompressibility makes `Φ` harmonic.

`FluidDynamics.Vorticity.vorticity_equation_general` proves these statements for every real
density, and `WantedExt.Physics.vorticity_equation` states them for a positive one.

## ii. Key results

- `FluidDynamics.Vorticity.curl_comp_basis_repr`: `WantedExt.Physics.euclideanCurl` agrees with
  Physlib's `Space.curl`.
- `FluidDynamics.Vorticity.vorticity_equation_general`: the vorticity equation and potential flow,
  for every real density.
- `WantedExt.Physics.vorticity_equation`: the same statement for a positive density.

## iii. Table of contents

- A. The Euclidean curl
- B. Derivatives in coordinates
- C. Jointly `C²` fields of position and time
- D. The vorticity equation
- E. Irrotational flow is potential flow
- F. The main results

## iv. References

- [D. Tong, *Fluid Mechanics* (§2.2.1, Eqs. (2.19)–(2.20), p. 26; §2.3, p. 32)][tong2026fluids]
-/

public section

/-!
## A. The Euclidean curl
-/

namespace WantedExt.Physics

/-- Curl in the standard oriented coordinates of Euclidean three-space. -/
@[expose] noncomputable def euclideanCurl
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 fun i =>
    fderiv ℝ f x (EuclideanSpace.single (i + 1) 1) (i + 2) -
      fderiv ℝ f x (EuclideanSpace.single (i + 2) 1) (i + 1)

end WantedExt.Physics

namespace FluidDynamics.Vorticity

open Filter Topology WantedExt.Physics

local notation "𝔼³" => EuclideanSpace ℝ (Fin 3)
local notation "𝐞" k:max => EuclideanSpace.single k (1 : ℝ)

private lemma euclideanCurl_apply (f : 𝔼³ → 𝔼³) (x : 𝔼³) (i : Fin 3) :
    euclideanCurl f x i =
      fderiv ℝ f x (𝐞 (i + 1)) (i + 2) - fderiv ℝ f x (𝐞 (i + 2)) (i + 1) := rfl

/-- **The Euclidean curl agrees with Physlib's curl.** Let `f : ℝ³ → ℝ³` be a map on
`EuclideanSpace ℝ (Fin 3)` and let `x` be a point of Physlib's `Space`. If `f` is differentiable
at `Space.basis.repr x`, then Physlib's `Space.curl` of `f ∘ Space.basis.repr` at `x` equals
`WantedExt.Physics.euclideanCurl f` at `Space.basis.repr x`.

Derived here from the chain rule. -/
lemma curl_comp_basis_repr (f : 𝔼³ → 𝔼³) {x : Space}
    (hf : DifferentiableAt ℝ f (Space.basis.repr x)) :
    Space.curl (f ∘ Space.basis.repr) x = euclideanCurl f (Space.basis.repr x) := by
  have key : ∀ i j : Fin 3, Space.deriv i (fun y => (f ∘ Space.basis.repr) y j) x =
      fderiv ℝ f (Space.basis.repr x) (𝐞 i) j := by
    intro i j
    have h : HasFDerivAt (fun y => (f ∘ Space.basis.repr) y j)
        (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).comp (fderiv ℝ f (Space.basis.repr x))).comp
          (Space.basis (d := 3)).repr.toContinuousLinearEquiv.toContinuousLinearMap) x :=
      (((PiLp.proj 2 (fun _ : Fin 3 => ℝ) j).hasFDerivAt.comp _ hf.hasFDerivAt).comp x
        (Space.basis (d := 3)).repr.toContinuousLinearEquiv.hasFDerivAt :)
    rw [Space.deriv_eq, h.fderiv]
    simp [OrthonormalBasis.repr_self]
  ext i
  simp only [Space.curl, euclideanCurl_apply, key]

/-!
## B. Derivatives in coordinates
-/

section Coordinates

variable {G X : Type*} [NormedAddCommGroup G] [NormedSpace ℝ G] [NormedAddCommGroup X]
  [NormedSpace ℝ X]

private lemma fderiv_clm_comp_apply {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    (T : X →L[ℝ] Y) {g : G → X} {x : G} (hg : DifferentiableAt ℝ g x) (u : G) :
    fderiv ℝ (fun y => T (g y)) x u = T (fderiv ℝ g x u) := by
  have h : HasFDerivAt (fun y => T (g y)) (T.comp (fderiv ℝ g x)) x :=
    T.hasFDerivAt.comp x hg.hasFDerivAt
  rw [h.fderiv]
  rfl

private lemma fderiv_apply_coord {h : G → 𝔼³} {x : G} (hh : DifferentiableAt ℝ h x) (u : G)
    (i : Fin 3) : fderiv ℝ (fun y => h y i) x u = fderiv ℝ h x u i :=
  fderiv_clm_comp_apply (PiLp.proj 2 (fun _ : Fin 3 => ℝ) i) hh u

private lemma fderiv_clm_apply_coord {M : G → 𝔼³ →L[ℝ] 𝔼³} {x : G} (hM : DifferentiableAt ℝ M x)
    (a : G) (b : 𝔼³) (i : Fin 3) : fderiv ℝ (fun y => M y b i) x a = fderiv ℝ M x a b i :=
  fderiv_clm_comp_apply ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ 𝔼³ b)) hM a

private lemma differentiableAt_clm_apply_coord {M : G → 𝔼³ →L[ℝ] 𝔼³} {x : G}
    (hM : DifferentiableAt ℝ M x) (b : 𝔼³) (i : Fin 3) :
    DifferentiableAt ℝ (fun y => M y b i) x :=
  ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp
    (ContinuousLinearMap.apply ℝ 𝔼³ b)).differentiableAt.comp x hM

private lemma apply_eq_sum_three (L : 𝔼³ →L[ℝ] X) (u : 𝔼³) :
    L u = u 0 • L (𝐞 0) + u 1 • L (𝐞 1) + u 2 • L (𝐞 2) := by
  have hu : u = u 0 • 𝐞 0 + u 1 • 𝐞 1 + u 2 • 𝐞 2 := by
    ext i
    fin_cases i <;> simp
  conv_lhs => rw [hu]
  simp only [map_add, map_smul]

private lemma gradient_apply_coord (g : 𝔼³ → ℝ) (y : 𝔼³) (i : Fin 3) :
    gradient g y i = fderiv ℝ g y (𝐞 i) := by
  have := InnerProductSpace.toDual_symm_apply (𝕜 := ℝ) (x := 𝐞 i) (y := fderiv ℝ g y)
  rw [EuclideanSpace.inner_single_right] at this
  simpa [gradient] using this

private lemma cross_apply_coord (a b : Fin 3 → ℝ) (k : Fin 3) :
    crossProduct a b k = a (k + 1) * b (k + 2) - a (k + 2) * b (k + 1) := by
  fin_cases k <;> simp [cross_apply]

/-- The derivative of a component of a cross product of two vector fields. -/
private lemma hasFDerivAt_cross_apply {a b : G → 𝔼³} {x : G} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (k : Fin 3) :
    HasFDerivAt (fun y => (WithLp.toLp 2 (crossProduct (a y) (b y)) : 𝔼³) k)
      (a x (k + 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (k + 2)).comp (fderiv ℝ b x) +
        b x (k + 2) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (k + 1)).comp (fderiv ℝ a x) -
        (a x (k + 2) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (k + 1)).comp (fderiv ℝ b x) +
          b x (k + 1) • (PiLp.proj 2 (fun _ : Fin 3 => ℝ) (k + 2)).comp (fderiv ℝ a x))) x := by
  have hc : ∀ (c : G → 𝔼³), DifferentiableAt ℝ c x → ∀ i : Fin 3,
      HasFDerivAt (fun y => c y i) ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).comp (fderiv ℝ c x)) x :=
    fun c hc i => ((PiLp.proj 2 (fun _ : Fin 3 => ℝ) i).hasFDerivAt.comp x hc.hasFDerivAt :)
  have h := ((hc a ha (k + 1)).mul (hc b hb (k + 2))).sub ((hc a ha (k + 2)).mul (hc b hb (k + 1)))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun y => ?_)
  simp only [cross_apply_coord]
  rfl

private lemma differentiableAt_cross {a b : G → 𝔼³} {x : G} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) :
    DifferentiableAt ℝ (fun y => (WithLp.toLp 2 (crossProduct (a y) (b y)) : 𝔼³)) x :=
  differentiableAt_euclidean.mpr fun k => (hasFDerivAt_cross_apply ha hb k).differentiableAt

private lemma fderiv_cross_apply {a b : G → 𝔼³} {x : G} (ha : DifferentiableAt ℝ a x)
    (hb : DifferentiableAt ℝ b x) (u : G) (k : Fin 3) :
    fderiv ℝ (fun y => (WithLp.toLp 2 (crossProduct (a y) (b y)) : 𝔼³)) x u k =
      fderiv ℝ a x u (k + 1) * b x (k + 2) + a x (k + 1) * fderiv ℝ b x u (k + 2) -
        (fderiv ℝ a x u (k + 2) * b x (k + 1) + a x (k + 2) * fderiv ℝ b x u (k + 1)) := by
  rw [← fderiv_apply_coord (differentiableAt_cross ha hb), (hasFDerivAt_cross_apply ha hb k).fderiv]
  simp only [sub_apply, add_apply, smul_apply, ContinuousLinearMap.comp_apply, PiLp.proj_apply,
    smul_eq_mul]
  ring

private lemma divergence_eq_sum_three (f : 𝔼³ → 𝔼³) (x : 𝔼³) :
    divergence ℝ f x = fderiv ℝ f x (𝐞 0) 0 + fderiv ℝ f x (𝐞 1) 1 + fderiv ℝ f x (𝐞 2) 2 := by
  rw [divergence_eq_sum_fderiv' (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis]
  simp [Fin.sum_univ_three]

private lemma inner_single_one (u : 𝔼³) (i : Fin 3) : inner ℝ u (𝐞 i) = u i := by
  rw [EuclideanSpace.inner_single_right]
  simp

end Coordinates

/-!
## C. Jointly `C²` fields of position and time
-/

section Joint

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {U : Set 𝔼³} {J : Set ℝ}
  {f : 𝔼³ → ℝ → X} {x : 𝔼³} {t : ℝ}

private lemma contDiffAt_uncurry (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => f z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    ContDiffAt ℝ 2 (fun z : 𝔼³ × ℝ => f z.1 z.2) (x, t) :=
  hf.contDiffAt ((hU.prod hJ).mem_nhds ⟨hx, ht⟩)

private lemma contDiffAt_slice (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => f z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    ContDiffAt ℝ 2 (fun y => f y t) x :=
  (contDiffAt_uncurry hU hJ hf hx ht).comp x (contDiffAt_id.prodMk contDiffAt_const)

private lemma differentiableAt_fderiv_slice (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => f z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    DifferentiableAt ℝ (fderiv ℝ (fun y => f y t)) x :=
  ((contDiffAt_slice hU hJ hf hx ht).fderiv_right (m := 1) (by norm_num)).differentiableAt
    one_ne_zero

private lemma fderiv_slice_eq {y : 𝔼³} {s : ℝ}
    (h : DifferentiableAt ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s)) :
    fderiv ℝ (fun y' => f y' s) y =
      (fderiv ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s)).comp (.inl ℝ 𝔼³ ℝ) := by
  have h2 : HasFDerivAt (fun y' => f y' s)
      ((fderiv ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s)).comp (.inl ℝ 𝔼³ ℝ)) y :=
    h.hasFDerivAt.comp (f := fun e : 𝔼³ => (e, s)) y (hasFDerivAt_prodMk_left y s)
  exact h2.fderiv

private lemma fderiv_time_eq {y : 𝔼³} {s : ℝ}
    (h : DifferentiableAt ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s)) :
    fderiv ℝ (f y) s 1 = fderiv ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s) (0, 1) := by
  have h2 : HasFDerivAt (f y)
      ((fderiv ℝ (fun z : 𝔼³ × ℝ => f z.1 z.2) (y, s)).comp (.inr ℝ 𝔼³ ℝ)) s :=
    h.hasFDerivAt.comp s (hasFDerivAt_prodMk_right y s)
  rw [h2.fderiv]
  rfl

/-- The spatial derivative and the time derivative of a jointly `C²` field commute. -/
private lemma fderiv_time_fderiv_slice (hU : IsOpen U) (hJ : IsOpen J)
    (hf : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => f z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    DifferentiableAt ℝ (fun s => fderiv ℝ (fun y => f y s) x) t ∧
      DifferentiableAt ℝ (fun y => fderiv ℝ (f y) t 1) x ∧
      ∀ a : 𝔼³, fderiv ℝ (fun s => fderiv ℝ (fun y => f y s) x) t 1 a =
        fderiv ℝ (fun y => fderiv ℝ (f y) t 1) x a := by
  set F := fun z : 𝔼³ × ℝ => f z.1 z.2 with hFdef
  have hF := contDiffAt_uncurry hU hJ hf hx ht
  have hL : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) (x, t)) (x, t) :=
    ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero).hasFDerivAt
  have hdiff : ∀ᶠ z in 𝓝 (x, t), DifferentiableAt ℝ F z := by
    filter_upwards [(hU.prod hJ).mem_nhds ⟨hx, ht⟩] with z hz
    exact (hf.differentiableOn (by norm_num) z hz).differentiableAt ((hU.prod hJ).mem_nhds hz)
  have e1 : (fun s => fderiv ℝ (fun y => f y s) x) =ᶠ[𝓝 t]
      fun s => (fderiv ℝ F (x, s)).comp (.inl ℝ 𝔼³ ℝ) := by
    have : Tendsto (fun s : ℝ => (x, s)) (𝓝 t) (𝓝 (x, t)) :=
      (continuous_const.prodMk continuous_id).tendsto t
    filter_upwards [this.eventually hdiff] with s hs using fderiv_slice_eq hs
  have e2 : (fun y => fderiv ℝ (f y) t 1) =ᶠ[𝓝 x] fun y => fderiv ℝ F (y, t) (0, 1) := by
    have : Tendsto (fun y : 𝔼³ => (y, t)) (𝓝 x) (𝓝 (x, t)) :=
      (continuous_id.prodMk continuous_const).tendsto x
    filter_upwards [this.eventually hdiff] with y hy using fderiv_time_eq hy
  have h1 : HasFDerivAt (fun s => (fderiv ℝ F (x, s)).comp (.inl ℝ 𝔼³ ℝ)) _ t :=
    (hL.comp t (hasFDerivAt_prodMk_right x t)).clm_comp
    (hasFDerivAt_const (ContinuousLinearMap.inl ℝ 𝔼³ ℝ) t)
  have h2 : HasFDerivAt (fun y => fderiv ℝ F (y, t) (0, 1)) _ x :=
    (hL.comp (f := fun e : 𝔼³ => (e, t)) x (hasFDerivAt_prodMk_left x t)).clm_apply
    (hasFDerivAt_const ((0, 1) : 𝔼³ × ℝ) x)
  refine ⟨h1.differentiableAt.congr_of_eventuallyEq e1,
    h2.differentiableAt.congr_of_eventuallyEq e2, fun a => ?_⟩
  rw [e1.fderiv_eq, e2.fderiv_eq, h1.fderiv, h2.fderiv]
  simpa using hF.isSymmSndFDerivAt (by simp) ((0 : 𝔼³), (1 : ℝ)) (a, (0 : ℝ))

end Joint

/-!
## D. The vorticity equation
-/

section Fluid

variable {U : Set 𝔼³} {J : Set ℝ} {v : 𝔼³ → ℝ → 𝔼³} {x : 𝔼³} {t : ℝ}

/-- The spatial derivative of the vorticity, in components. -/
private lemma fderiv_euclideanCurl_slice_apply (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J)
    (u : 𝔼³) (m : Fin 3) :
    fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x u m =
      fderiv ℝ (fderiv ℝ (fun y => v y t)) x u (𝐞 (m + 1)) (m + 2) -
        fderiv ℝ (fderiv ℝ (fun y => v y t)) x u (𝐞 (m + 2)) (m + 1) := by
  have hD := differentiableAt_fderiv_slice hU hJ hv hx ht
  have hc : ∀ i, DifferentiableAt ℝ (fun y => euclideanCurl (fun y' => v y' t) y i) x :=
    fun i => (differentiableAt_clm_apply_coord hD _ _).sub (differentiableAt_clm_apply_coord hD _ _)
  rw [← fderiv_apply_coord (differentiableAt_euclidean.mpr hc)]
  simp only [euclideanCurl_apply]
  rw [fderiv_fun_sub (differentiableAt_clm_apply_coord hD _ _)
    (differentiableAt_clm_apply_coord hD _ _)]
  simp only [sub_apply, fderiv_clm_apply_coord hD]

/-- The time derivative of the vorticity, in components. -/
private lemma fderiv_time_euclideanCurl_apply (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J)
    (m : Fin 3) :
    fderiv ℝ (fun s => euclideanCurl (fun y => v y s) x) t 1 m =
      fderiv ℝ (fun y => fderiv ℝ (v y) t 1) x (𝐞 (m + 1)) (m + 2) -
        fderiv ℝ (fun y => fderiv ℝ (v y) t 1) x (𝐞 (m + 2)) (m + 1) := by
  obtain ⟨hM, -, hmix⟩ := fderiv_time_fderiv_slice hU hJ hv hx ht
  have hc : ∀ i, DifferentiableAt ℝ (fun s => euclideanCurl (fun y => v y s) x i) t :=
    fun i => (differentiableAt_clm_apply_coord hM _ _).sub (differentiableAt_clm_apply_coord hM _ _)
  rw [← fderiv_apply_coord (differentiableAt_euclidean.mpr hc)]
  simp only [euclideanCurl_apply]
  rw [fderiv_fun_sub (differentiableAt_clm_apply_coord hM _ _)
    (differentiableAt_clm_apply_coord hM _ _)]
  simp only [sub_apply, fderiv_clm_apply_coord hM, hmix]

/-- The spatial derivative of Euler's momentum equation, in components. -/
private lemma euler_fderiv (hU : IsOpen U) (hJ : IsOpen J) (ρ : ℝ) {p φ : 𝔼³ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hx : x ∈ U) (ht : t ∈ J) (k i : Fin 3) :
    fderiv ℝ (fun y => fderiv ℝ (v y) t 1) x (𝐞 k) i +
      (v x t 0 * fderiv ℝ (fderiv ℝ (fun y => v y t)) x (𝐞 k) (𝐞 0) i +
        v x t 1 * fderiv ℝ (fderiv ℝ (fun y => v y t)) x (𝐞 k) (𝐞 1) i +
        v x t 2 * fderiv ℝ (fderiv ℝ (fun y => v y t)) x (𝐞 k) (𝐞 2) i) +
      (fderiv ℝ (fun y => v y t) x (𝐞 k) 0 * fderiv ℝ (fun y => v y t) x (𝐞 0) i +
        fderiv ℝ (fun y => v y t) x (𝐞 k) 1 * fderiv ℝ (fun y => v y t) x (𝐞 1) i +
        fderiv ℝ (fun y => v y t) x (𝐞 k) 2 * fderiv ℝ (fun y => v y t) x (𝐞 2) i) =
    -(ρ⁻¹ * fderiv ℝ (fderiv ℝ (fun y => p y t)) x (𝐞 k) (𝐞 i)) -
      fderiv ℝ (fderiv ℝ (fun y => φ y t)) x (𝐞 k) (𝐞 i) := by
  have hvt := (contDiffAt_slice hU hJ hv hx ht).differentiableAt (by norm_num)
  have hDv := differentiableAt_fderiv_slice hU hJ hv hx ht
  have hDp := differentiableAt_fderiv_slice hU hJ hp hx ht
  have hDφ := differentiableAt_fderiv_slice hU hJ hφ hx ht
  obtain ⟨-, hT, -⟩ := fderiv_time_fderiv_slice hU hJ hv hx ht
  have hA : DifferentiableAt ℝ (fun y => fderiv ℝ (fun y' => v y' t) y (v y t)) x :=
    hDv.clm_apply hvt
  have hG : DifferentiableAt ℝ
      (fun y => fderiv ℝ (v y) t 1 + fderiv ℝ (fun y' => v y' t) y (v y t)) x := hT.add hA
  have hev : (fun y => (fderiv ℝ (v y) t 1 + fderiv ℝ (fun y' => v y' t) y (v y t)) i) =ᶠ[𝓝 x]
      fun y => -(ρ⁻¹ * fderiv ℝ (fun y' => p y' t) y (𝐞 i)) -
        fderiv ℝ (fun y' => φ y' t) y (𝐞 i) := by
    filter_upwards [hU.mem_nhds hx] with y hy
    rw [hEuler y hy t ht]
    simp [gradient_apply_coord]
  have key := congrArg (fun L : 𝔼³ →L[ℝ] ℝ => L (𝐞 k)) hev.fderiv_eq
  simp only at key
  have hR : HasFDerivAt (fun y => -(ρ⁻¹ * fderiv ℝ (fun y' => p y' t) y (𝐞 i)) -
      fderiv ℝ (fun y' => φ y' t) y (𝐞 i)) _ x :=
    (((ContinuousLinearMap.apply ℝ ℝ (𝐞 i)).hasFDerivAt.comp x hDp.hasFDerivAt).const_mul
      ρ⁻¹).neg.sub ((ContinuousLinearMap.apply ℝ ℝ (𝐞 i)).hasFDerivAt.comp x hDφ.hasFDerivAt)
  rw [fderiv_apply_coord hG, fderiv_fun_add hT hA, fderiv_clm_apply hDv hvt, hR.fderiv] at key
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply] at key
  rw [apply_eq_sum_three (fderiv ℝ (fderiv ℝ (fun y => v y t)) x (𝐞 k)) (v x t),
    apply_eq_sum_three (fderiv ℝ (fun y => v y t) x) (fderiv ℝ (fun y => v y t) x (𝐞 k))] at key
  simp only [neg_apply, sub_apply, smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.apply_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] at key
  linear_combination key

private lemma differentiableAt_euclideanCurl_slice (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    DifferentiableAt ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x := by
  have hD := differentiableAt_fderiv_slice hU hJ hv hx ht
  exact differentiableAt_euclidean.mpr fun i =>
    (differentiableAt_clm_apply_coord hD _ _).sub (differentiableAt_clm_apply_coord hD _ _)

private lemma fin_three_cases (m : Fin 3) : m = 0 ∨ m = 1 ∨ m = 2 := by
  fin_cases m <;> simp

/-- The algebra behind `∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v`, with `A k i = ∂ₖvᵢ`, `T k i = ∂ₖ∂ₜvᵢ`,
`S k j i = ∂ₖ∂ⱼvᵢ`, `w = v`, and `Pp`, `Pφ` the Hessians of `p` and `φ`: `hE` is the spatial
derivative of Euler's equation, and the conclusion is the `m`-th component of its curl. -/
private lemma transport_algebra (A T Pp Pφ : Fin 3 → Fin 3 → ℝ) (S : Fin 3 → Fin 3 → Fin 3 → ℝ)
    (w : Fin 3 → ℝ) (c : ℝ) (hS : ∀ k j i, S k j i = S j k i) (hPp : ∀ k i, Pp k i = Pp i k)
    (hPφ : ∀ k i, Pφ k i = Pφ i k)
    (hE : ∀ k i, T k i + (w 0 * S k 0 i + w 1 * S k 1 i + w 2 * S k 2 i) +
      (A k 0 * A 0 i + A k 1 * A 1 i + A k 2 * A 2 i) = -(c * Pp k i) - Pφ k i)
    (hdiv : A 0 0 + A 1 1 + A 2 2 = 0) (m : Fin 3) :
    T (m + 1) (m + 2) - T (m + 2) (m + 1) +
      (w 0 * S 0 (m + 1) (m + 2) + w 1 * S 1 (m + 1) (m + 2) + w 2 * S 2 (m + 1) (m + 2) -
        (w 0 * S 0 (m + 2) (m + 1) + w 1 * S 1 (m + 2) (m + 1) + w 2 * S 2 (m + 2) (m + 1))) =
    (A (0 + 1) (0 + 2) - A (0 + 2) (0 + 1)) * A 0 m +
      (A (1 + 1) (1 + 2) - A (1 + 2) (1 + 1)) * A 1 m +
      (A (2 + 1) (2 + 2) - A (2 + 2) (2 + 1)) * A 2 m := by
  rcases fin_three_cases m with rfl | rfl | rfl
  · have h1 := hE 1 2
    have h2 := hE 2 1
    simp only [Fin.isValue, Fin.reduceAdd] at h1 h2 ⊢
    rw [hS 0 1 2, hS 2 1 2, hS 0 2 1, hS 1 2 1]
    rw [hPp 2 1, hPφ 2 1] at h2
    linear_combination h1 - h2 - (A 1 2 - A 2 1) * hdiv
  · have h1 := hE 2 0
    have h2 := hE 0 2
    simp only [Fin.isValue, Fin.reduceAdd] at h1 h2 ⊢
    rw [hS 0 2 0, hS 1 2 0, hS 1 0 2, hS 2 0 2]
    rw [hPp 0 2, hPφ 0 2] at h2
    linear_combination h1 - h2 - (A 2 0 - A 0 2) * hdiv
  · have h1 := hE 0 1
    have h2 := hE 1 0
    simp only [Fin.isValue, Fin.reduceAdd] at h1 h2 ⊢
    rw [hS 1 0 1, hS 2 0 1, hS 0 1 0, hS 2 1 0]
    rw [hPp 1 0, hPφ 1 0] at h2
    linear_combination h1 - h2 - (A 0 1 - A 1 0) * hdiv

/-- The algebra behind `∂ₜΩ + curl (Ω × v) = 0`, with `A k i = ∂ₖvᵢ`, `B k i = ∂ₖΩᵢ` and
`τ = ∂ₜΩ`: it uses `curl (Ω × v) = (v · ∇)Ω - (Ω · ∇)v + Ω div v - v div Ω` in components. -/
private lemma cross_algebra (A B : Fin 3 → Fin 3 → ℝ) (Ω w τ : Fin 3 → ℝ)
    (hb : ∀ m, τ m + (w 0 * B 0 m + w 1 * B 1 m + w 2 * B 2 m) =
      Ω 0 * A 0 m + Ω 1 * A 1 m + Ω 2 * A 2 m)
    (hdv : A 0 0 + A 1 1 + A 2 2 = 0) (hdΩ : B 0 0 + B 1 1 + B 2 2 = 0) (m : Fin 3) :
    τ m + (B (m + 1) (m + 2 + 1) * w (m + 2 + 2) + Ω (m + 2 + 1) * A (m + 1) (m + 2 + 2) -
        (B (m + 1) (m + 2 + 2) * w (m + 2 + 1) + Ω (m + 2 + 2) * A (m + 1) (m + 2 + 1)) -
      (B (m + 2) (m + 1 + 1) * w (m + 1 + 2) + Ω (m + 1 + 1) * A (m + 2) (m + 1 + 2) -
        (B (m + 2) (m + 1 + 2) * w (m + 1 + 1) + Ω (m + 1 + 2) * A (m + 2) (m + 1 + 1)))) = 0 := by
  have h := hb m
  rcases fin_three_cases m with rfl | rfl | rfl
  · simp only [Fin.isValue, Fin.reduceAdd] at h ⊢
    linear_combination h + Ω 0 * hdv - w 0 * hdΩ
  · simp only [Fin.isValue, Fin.reduceAdd] at h ⊢
    linear_combination h + Ω 1 * hdv - w 1 * hdΩ
  · simp only [Fin.isValue, Fin.reduceAdd] at h ⊢
    linear_combination h + Ω 2 * hdv - w 2 * hdΩ

/-- The vorticity equation in the form `∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v`. -/
private lemma vorticity_transport (hU : IsOpen U) (hJ : IsOpen J) (ρ : ℝ) {p φ : 𝔼³ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, divergence ℝ (fun y => v y t) x = 0)
    (hx : x ∈ U) (ht : t ∈ J) :
    fderiv ℝ (fun s => euclideanCurl (fun y => v y s) x) t 1 +
        fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x (v x t) =
      fderiv ℝ (fun y => v y t) x (euclideanCurl (fun y => v y t) x) := by
  have hdiv := hIncompressible x hx t ht
  rw [divergence_eq_sum_three] at hdiv
  have hsv := (contDiffAt_slice hU hJ hv hx ht).isSymmSndFDerivAt (by simp)
  have hsp := (contDiffAt_slice hU hJ hp hx ht).isSymmSndFDerivAt (by simp)
  have hsφ := (contDiffAt_slice hU hJ hφ hx ht).isSymmSndFDerivAt (by simp)
  have h := transport_algebra (fun k i => fderiv ℝ (fun y => v y t) x (𝐞 k) i)
    (fun k i => fderiv ℝ (fun y => fderiv ℝ (v y) t 1) x (𝐞 k) i)
    (fun k i => fderiv ℝ (fderiv ℝ (fun y => p y t)) x (𝐞 k) (𝐞 i))
    (fun k i => fderiv ℝ (fderiv ℝ (fun y => φ y t)) x (𝐞 k) (𝐞 i))
    (fun k j i => fderiv ℝ (fderiv ℝ (fun y => v y t)) x (𝐞 k) (𝐞 j) i) (fun i => v x t i) ρ⁻¹
    (fun k j i => by simp only [hsv (𝐞 k) (𝐞 j)]) (fun k i => hsp (𝐞 k) (𝐞 i))
    (fun k i => hsφ (𝐞 k) (𝐞 i)) (euler_fderiv hU hJ ρ hv hp hφ hEuler hx ht) hdiv
  ext m
  rw [PiLp.add_apply, fderiv_time_euclideanCurl_apply hU hJ hv hx ht,
    fderiv_euclideanCurl_slice_apply hU hJ hv hx ht,
    apply_eq_sum_three (fderiv ℝ (fderiv ℝ (fun y => v y t)) x) (v x t),
    apply_eq_sum_three (fderiv ℝ (fun y => v y t) x) (euclideanCurl (fun y => v y t) x)]
  simp only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
    euclideanCurl_apply]
  exact h m

/-- The vorticity is divergence-free. -/
private lemma divergence_euclideanCurl_slice (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J)) (hx : x ∈ U) (ht : t ∈ J) :
    divergence ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x = 0 := by
  have hs := (contDiffAt_slice hU hJ hv hx ht).isSymmSndFDerivAt (by simp)
  rw [divergence_eq_sum_three]
  simp only [fderiv_euclideanCurl_slice_apply hU hJ hv hx ht, Fin.isValue, Fin.reduceAdd]
  rw [hs (𝐞 0) (𝐞 1), hs (𝐞 0) (𝐞 2), hs (𝐞 1) (𝐞 2)]
  ring

/-- The vorticity equation in the form `∂ₜΩ + curl (Ω × v) = 0`. -/
private lemma vorticity_curl_form (hU : IsOpen U) (hJ : IsOpen J) (ρ : ℝ) {p φ : 𝔼³ → ℝ → ℝ}
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, divergence ℝ (fun y => v y t) x = 0)
    (hx : x ∈ U) (ht : t ∈ J) :
    fderiv ℝ (fun s => euclideanCurl (fun y => v y s) x) t 1 +
      euclideanCurl (fun y => WithLp.toLp 2
        (crossProduct (euclideanCurl (fun y' => v y' t) y) (v y t))) x = 0 := by
  have hb := vorticity_transport hU hJ ρ hv hp hφ hEuler hIncompressible hx ht
  have hdΩ := divergence_euclideanCurl_slice hU hJ hv hx ht
  have hdv := hIncompressible x hx t ht
  rw [divergence_eq_sum_three] at hdΩ hdv
  have hΩd := differentiableAt_euclideanCurl_slice hU hJ hv hx ht
  have hvd := (contDiffAt_slice hU hJ hv hx ht).differentiableAt (by norm_num)
  have hbm : ∀ m : Fin 3, fderiv ℝ (fun s => euclideanCurl (fun y => v y s) x) t 1 m +
      (v x t 0 * fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x (𝐞 0) m +
        v x t 1 * fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x (𝐞 1) m +
        v x t 2 * fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x (𝐞 2) m) =
      euclideanCurl (fun y => v y t) x 0 * fderiv ℝ (fun y => v y t) x (𝐞 0) m +
        euclideanCurl (fun y => v y t) x 1 * fderiv ℝ (fun y => v y t) x (𝐞 1) m +
        euclideanCurl (fun y => v y t) x 2 * fderiv ℝ (fun y => v y t) x (𝐞 2) m := by
    intro m
    have h := congrArg (fun u : 𝔼³ => u m) hb
    simp only [PiLp.add_apply] at h
    rw [apply_eq_sum_three (fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x) (v x t),
      apply_eq_sum_three (fderiv ℝ (fun y => v y t) x) (euclideanCurl (fun y => v y t) x)] at h
    simpa only [add_apply, smul_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] using h
  ext m
  rw [PiLp.add_apply, euclideanCurl_apply, fderiv_cross_apply hΩd hvd,
    fderiv_cross_apply hΩd hvd]
  exact cross_algebra (fun k i => fderiv ℝ (fun y => v y t) x (𝐞 k) i)
    (fun k i => fderiv ℝ (fun y => euclideanCurl (fun y' => v y' t) y) x (𝐞 k) i)
    (fun i => euclideanCurl (fun y => v y t) x i) (fun i => v x t i)
    (fun i => fderiv ℝ (fun s => euclideanCurl (fun y => v y s) x) t 1 i) hbm hdv hdΩ m

/-!
## E. Irrotational flow is potential flow
-/

/-- An irrotational incompressible velocity on a simply connected open set is the gradient of a
harmonic potential. -/
private lemma potential_flow (hU : IsOpen U) (hJ : IsOpen J)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J))
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, divergence ℝ (fun y => v y t) x = 0)
    (hΩ : ∀ x ∈ U, euclideanCurl (fun y => v y t) x = 0) (hUs : IsSimplyConnected U)
    (ht : t ∈ J) :
    ∃ Φ : 𝔼³ → ℝ, ContDiffOn ℝ 2 Φ U ∧
      ∀ x ∈ U, v x t = gradient Φ x ∧ Laplacian.laplacian Φ x = 0 := by
  set ω : 𝔼³ → 𝔼³ →L[ℝ] ℝ := fun y => innerSL ℝ (v y t) with hω_def
  have hvt : ContDiffOn ℝ 2 (fun y => v y t) U :=
    fun y hy => (contDiffAt_slice hU hJ hv hy ht).contDiffWithinAt
  have hω : ContDiffOn ℝ 1 ω U := ((innerSL ℝ).contDiff.comp_contDiffOn hvt).of_le (by norm_num)
  have hdω : ∀ y ∈ U, ∀ a b, fderiv ℝ ω y a b = inner ℝ (fderiv ℝ (fun y => v y t) y a) b := by
    intro y hy a b
    have h : HasFDerivAt ω ((innerSL ℝ).comp (fderiv ℝ (fun y => v y t) y)) y :=
      (innerSL ℝ).hasFDerivAt.comp y
        ((contDiffAt_slice hU hJ hv hy ht).differentiableAt (by norm_num)).hasFDerivAt
    rw [h.fderiv]
    rfl
  have hsymm : ∀ y ∈ U, ∀ a b, fderiv ℝ ω y a b = fderiv ℝ ω y b a := by
    intro y hy a b
    have c : ∀ i, euclideanCurl (fun y => v y t) y i = 0 := fun i => by rw [hΩ y hy]; rfl
    have c0 := c 0
    have c1 := c 1
    have c2 := c 2
    simp only [euclideanCurl_apply, Fin.isValue, Fin.reduceAdd] at c0 c1 c2
    rw [hdω y hy, hdω y hy, apply_eq_sum_three (fderiv ℝ (fun y => v y t) y) a,
      apply_eq_sum_three (fderiv ℝ (fun y => v y t) y) b]
    simp only [PiLp.inner_apply, Fin.sum_univ_three, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, RCLike.inner_apply, conj_trivial]
    linear_combination (a 0 * b 1 - b 0 * a 1) * c2 - (a 0 * b 2 - b 0 * a 2) * c1 +
      (a 1 * b 2 - b 1 * a 2) * c0
  obtain ⟨Φ, hΦ, hΦd⟩ :=
    hUs.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric hU le_rfl hω hsymm
  refine ⟨Φ, hΦ.of_le (by norm_num), fun y hy => ⟨?_, ?_⟩⟩
  · ext i
    rw [gradient_apply_coord, (hΦd y hy).fderiv, hω_def]
    simp [inner_single_one]
  · have hev : fderiv ℝ Φ =ᶠ[𝓝 y] ω := by
      filter_upwards [hU.mem_nhds hy] with z hz using (hΦd z hz).fderiv
    have hdiv := hIncompressible y hy t ht
    rw [divergence_eq_sum_three] at hdiv
    rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis Φ
      (EuclideanSpace.basisFun (Fin 3) ℝ)]
    simp only [iteratedFDeriv_two_apply, Fin.sum_univ_three, EuclideanSpace.basisFun_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, hev.fderiv_eq, hdω y hy, inner_single_one]
    linear_combination hdiv

/-!
## F. The main results
-/

/-- **The vorticity equation of an ideal incompressible fluid.** Let `U ⊆ ℝ³` (points of
`EuclideanSpace ℝ (Fin 3)`) and `J ⊆ ℝ` be open sets, let `ρ` be any real number (for `ρ = 0`,
`ρ⁻¹` is read as `0`), and let the velocity `v`, the pressure `p` and the body-force potential
`φ`, functions of position and time, be jointly `C²` on `U × J`. Suppose that Euler's momentum
equation `∂ₜv + (v · ∇)v = -ρ⁻¹ ∇p - ∇φ` and incompressibility `div v = 0` hold at every point
of `U × J`. Then the vorticity `Ω = curl v` (`WantedExt.Physics.euclideanCurl` of `v` at fixed
time) satisfies, at every point of `U × J`, `∂ₜΩ + curl (Ω × v) = 0`,
`∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v` and `div Ω = 0`. If moreover `Ω` vanishes at every point of `U × J`
and `U` is simply connected, then for each `t ∈ J` some `Φ : ℝ³ → ℝ`, `C²` on `U`, satisfies
`v (x, t) = ∇Φ (x)` and `ΔΦ (x) = 0` for every `x ∈ U`. Here `∂ₜ` is the derivative in time at
fixed position, the spatial operators act at fixed time, and all derivatives are ordinary
derivatives on the ambient spaces.

The source takes the curl of Euler's equation, written with the body force per unit volume
`-∇(ρ φ)`, to obtain both forms of the vorticity equation, uses that `Ω` is divergence-free as a
curl, and, discussing steady potential flow, states that on a simply connected domain a curl-free
velocity is the gradient of a potential, which incompressibility makes harmonic. Derived here:
the statement for every real `ρ`, the regularity hypotheses, and the potential at each time of an
unsteady flow, from
`IsSimplyConnected.exists_contDiffOn_forall_hasFDerivAt_of_fderiv_symmetric`.

Source: [D. Tong, *Fluid Mechanics* (§2.2.1, Eqs. (2.19)–(2.20), p. 26; §2.3,
p. 32)][tong2026fluids]. -/
theorem vorticity_equation_general (U : Set 𝔼³) (J : Set ℝ) (hU : IsOpen U) (hJ : IsOpen J)
    (ρ : ℝ) (v : 𝔼³ → ℝ → 𝔼³) (p φ : 𝔼³ → ℝ → ℝ)
    (hv : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : 𝔼³ × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, divergence ℝ (fun y => v y t) x = 0) :
    let Ω : 𝔼³ → ℝ → 𝔼³ := fun x t => euclideanCurl (fun y => v y t) x
    (∀ x ∈ U, ∀ t ∈ J,
      (fderiv ℝ (Ω x) t 1 + euclideanCurl
        (fun y => WithLp.toLp 2 (crossProduct (Ω y t) (v y t))) x = 0) ∧
      (fderiv ℝ (Ω x) t 1 + fderiv ℝ (fun y => Ω y t) x (v x t) =
        fderiv ℝ (fun y => v y t) x (Ω x t)) ∧
      divergence ℝ (fun y => Ω y t) x = 0) ∧
    ((∀ x ∈ U, ∀ t ∈ J, Ω x t = 0) → IsSimplyConnected U →
      ∀ t ∈ J, ∃ Φ : 𝔼³ → ℝ,
        ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, v x t = gradient Φ x ∧ Laplacian.laplacian Φ x = 0) := by
  intro Ω
  refine ⟨fun x hx t ht => ⟨?_, ?_, ?_⟩, fun hΩ hUs t ht => ?_⟩
  · exact vorticity_curl_form hU hJ ρ hv hp hφ hEuler hIncompressible hx ht
  · exact vorticity_transport hU hJ ρ hv hp hφ hEuler hIncompressible hx ht
  · exact divergence_euclideanCurl_slice hU hJ hv hx ht
  · exact potential_flow hU hJ hv hIncompressible (fun x hx => hΩ x hx t ht) hUs ht

end Fluid

end FluidDynamics.Vorticity

namespace WantedExt.Physics

open FluidDynamics.Vorticity

/-- On open spatial and time domains `U` and `J`, a jointly `C²` inviscid incompressible fluid
with constant density `ρ > 0`, pressure `p`, and conservative body-force potential `φ` (the
velocity `v`, `p` and `φ` each jointly `C²` on `U × J`), satisfying
Euler's momentum equation, has vorticity `Ω = curl v` satisfying
`∂ₜΩ + curl (Ω × v) = 0`, equivalently `∂ₜΩ + (v · ∇)Ω = (Ω · ∇)v`, and `div Ω = 0`.
If `Ω` vanishes throughout `U × J` and `U` is simply connected, each time slice has a `C²`
spatial potential `Φ` with `v = gradient Φ` and zero spatial Laplacian. The potential may depend
on time. Derivatives are ordinary ambient derivatives evaluated on the open domains.

Follows from `FluidDynamics.Vorticity.vorticity_equation_general`, which holds for every real
`ρ`; the hypothesis `0 < ρ` of the wanted statement is kept but not used. The statement for every
real `ρ`, the regularity hypotheses, and the potential at each time of an unsteady flow are derived
here, in `FluidDynamics.Vorticity.vorticity_equation_general`.

Sources: R. P. Feynman, R. B. Leighton and M. Sands, *The Feynman Lectures on Physics*, Volume II,
New Millennium Edition, Basic Books (2010), Section 40-2, Eqs. (40.6)–(40.9), Section 40-5,
Section 41-2, Eq. (41.17), and Section 41-3, Eq. (41.23); free online edition, California
Institute of Technology, https://www.feynmanlectures.caltech.edu/II_40.html and
https://www.feynmanlectures.caltech.edu/II_41.html (not read; unverified).

Source: [D. Tong, *Fluid Mechanics* (§2.2.1, Eqs. (2.19)–(2.20), p. 26; §2.3,
p. 32)][tong2026fluids]. -/
theorem vorticity_equation
    (U : Set (EuclideanSpace ℝ (Fin 3))) (J : Set ℝ)
    (hU : IsOpen U) (hJ : IsOpen J) (ρ : ℝ) (_hρ : 0 < ρ)
    (v : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3))
    (p φ : EuclideanSpace ℝ (Fin 3) → ℝ → ℝ)
    (hv : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => v z.1 z.2) (U ×ˢ J))
    (hp : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => p z.1 z.2) (U ×ˢ J))
    (hφ : ContDiffOn ℝ 2 (fun z : EuclideanSpace ℝ (Fin 3) × ℝ => φ z.1 z.2) (U ×ˢ J))
    (hEuler : ∀ x ∈ U, ∀ t ∈ J,
      fderiv ℝ (v x) t 1 + fderiv ℝ (fun y => v y t) x (v x t) =
        -(ρ⁻¹) • gradient (fun y => p y t) x - gradient (fun y => φ y t) x)
    (hIncompressible : ∀ x ∈ U, ∀ t ∈ J, divergence ℝ (fun y => v y t) x = 0) :
    let Ω : EuclideanSpace ℝ (Fin 3) → ℝ → EuclideanSpace ℝ (Fin 3) :=
      fun x t => euclideanCurl (fun y => v y t) x
    (∀ x ∈ U, ∀ t ∈ J,
      (fderiv ℝ (Ω x) t 1 + euclideanCurl
        (fun y => WithLp.toLp 2 (crossProduct (Ω y t) (v y t))) x = 0) ∧
      (fderiv ℝ (Ω x) t 1 + fderiv ℝ (fun y => Ω y t) x (v x t) =
        fderiv ℝ (fun y => v y t) x (Ω x t)) ∧
      divergence ℝ (fun y => Ω y t) x = 0) ∧
    ((∀ x ∈ U, ∀ t ∈ J, Ω x t = 0) → IsSimplyConnected U →
      ∀ t ∈ J, ∃ Φ : EuclideanSpace ℝ (Fin 3) → ℝ,
        ContDiffOn ℝ 2 Φ U ∧
        ∀ x ∈ U, v x t = gradient Φ x ∧ Laplacian.laplacian Φ x = 0) :=
  vorticity_equation_general U J hU hJ ρ v p φ hv hp hφ hEuler hIncompressible

end WantedExt.Physics
