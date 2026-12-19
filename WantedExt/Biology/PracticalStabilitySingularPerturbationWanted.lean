/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Basic
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Analysis.ODE.Basic

@[expose] public section

open Filter Set
open scoped Topology

namespace WantedExt.Biology.PracticalStabilitySingularPerturbationWanted

/-- Data for the singularly perturbed system `x' = f x z`, `ε z' = g x z ε`, including the
slow domain, fast domain, region on which the slow Lyapunov estimate holds, and quasi-steady
state `h`. -/
structure Model (n m : ℕ) where
  Dx : Set (Fin n → ℝ)
  Dz : Set (Fin m → ℝ)
  OmegaX : Set (Fin n → ℝ)
  f : (Fin n → ℝ) → (Fin m → ℝ) → (Fin n → ℝ)
  g : (Fin n → ℝ) → (Fin m → ℝ) → ℝ → (Fin m → ℝ)
  h : (Fin n → ℝ) → (Fin m → ℝ)

/-- Lyapunov functions, their Fréchet derivatives, and the constants in Assumptions 1–4 of
Waldherr and Allgöwer. -/
structure LyapunovData (n m : ℕ) where
  VS : (Fin n → ℝ) → ℝ
  VB : (Fin n → ℝ) → (Fin m → ℝ) → ℝ
  dh : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] (Fin m → ℝ))
  dVS : (Fin n → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)
  dVBx : (Fin n → ℝ) → (Fin m → ℝ) → ((Fin n → ℝ) →L[ℝ] ℝ)
  dVBy : (Fin n → ℝ) → (Fin m → ℝ) → ((Fin m → ℝ) →L[ℝ] ℝ)
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ
  c7 : ℝ
  c8 : ℝ
  c9 : ℝ
  c10 : ℝ
  c11 : ℝ
  c12 : ℝ
  d1 : ℝ
  d2 : ℝ
  d3 : ℝ
  d4 : ℝ
  D : ℝ

/-- The autonomous vector field of the full singularly perturbed system for `ε ≠ 0`. -/
noncomputable def Model.field {n m : ℕ} (M : Model n m) (ε : ℝ)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (M.f p.1 p.2, ε⁻¹ • M.g p.1 p.2 ε)

/-- A forward solution of the full system that remains in `Dx × Dz`. -/
def Model.IsSolution {n m : ℕ} (M : Model n m) (ε : ℝ)
    (w : ℝ → (Fin n → ℝ) × (Fin m → ℝ)) : Prop :=
  IsIntegralCurveOn w (fun _ ↦ M.field ε) (Ici 0) ∧ MapsTo w (Ici 0) (M.Dx ×ˢ M.Dz)

/-- The state centered at the unperturbed equilibrium `(0, h 0)`. -/
def Model.centeredState {n m : ℕ} (M : Model n m)
    (p : (Fin n → ℝ) × (Fin m → ℝ)) : (Fin n → ℝ) × (Fin m → ℝ) :=
  (p.1, p.2 - M.h 0)

/-- The class-`KL` properties used in the practical-stability estimate: continuity on the
nonnegative quadrant, class-`K` dependence on the initial radius, and decay to zero in time. -/
def IsClassKL (beta : ℝ → ℝ → ℝ) : Prop :=
  ContinuousOn (Function.uncurry beta) (Ici 0 ×ˢ Ici 0) ∧
    (∀ t ∈ Ici (0 : ℝ), beta 0 t = 0 ∧ StrictMonoOn (fun r ↦ beta r t) (Ici 0)) ∧
    ∀ r > 0, StrictAntiOn (beta r) (Ici 0) ∧ Tendsto (beta r) atTop (𝓝 0)

/-- Assumptions 1–4 of Waldherr and Allgöwer. The derivative maps in `L` are required to be
the actual Fréchet derivatives, so the four displayed interconnection estimates are conditions
on the source's partial derivatives rather than abstract stand-ins. -/
def Assumptions {n m : ℕ} (M : Model n m) (L : LyapunovData n m) : Prop :=
  Convex ℝ M.Dx ∧ IsCompact M.OmegaX ∧ M.OmegaX ⊆ M.Dx ∧ MapsTo M.h M.Dx M.Dz ∧
    ContDiffOn ℝ 1 (fun p : (Fin n → ℝ) × (Fin m → ℝ) ↦ M.f p.1 p.2)
      (M.Dx ×ˢ M.Dz) ∧
    ContDiffOn ℝ 1 (fun p : ((Fin n → ℝ) × (Fin m → ℝ)) × ℝ ↦
      M.g p.1.1 p.1.2 p.2) ((M.Dx ×ˢ M.Dz) ×ˢ univ) ∧
    ContDiffOn ℝ 1 M.h M.Dx ∧
    (∀ x ∈ M.Dx, HasFDerivAt M.h (L.dh x) x ∧ ‖L.dh x‖ ≤ L.c1) ∧
    (∀ x ∈ M.Dx, M.g x (M.h x) 0 = 0) ∧ M.f 0 (M.h 0) = 0 ∧
    (∀ x ∈ M.Dx, HasFDerivAt L.VS (L.dVS x) x) ∧
    (∀ x ∈ M.Dx, ∀ y, y + M.h x ∈ M.Dz →
      HasFDerivAt (fun y' ↦ L.VB x y') (L.dVBy x y) y ∧
      HasFDerivAt (fun x' ↦ L.VB x' y) (L.dVBx x y) x) ∧
    0 < L.c1 ∧ 0 < L.c2 ∧ 0 < L.c3 ∧
    0 ≤ L.c4 ∧ 0 ≤ L.c5 ∧ 0 ≤ L.c6 ∧ 0 ≤ L.c7 ∧ 0 ≤ L.c8 ∧ 0 ≤ L.c9 ∧
    0 ≤ L.c10 ∧ 0 ≤ L.c11 ∧ 0 ≤ L.c12 ∧
    0 < L.d1 ∧ 0 < L.d2 ∧ 0 < L.d3 ∧ 0 < L.d4 ∧ 0 < L.D ∧
    {x | L.d1 * ‖x‖ ^ 2 ≤ L.D} ⊆ M.OmegaX ∧
    (∀ x ∈ M.OmegaX,
      L.d1 * ‖x‖ ^ 2 ≤ L.VS x ∧ L.VS x ≤ L.d2 * ‖x‖ ^ 2 ∧
      L.dVS x (M.f x (M.h x)) ≤ -L.c2 * ‖x‖ ^ 2) ∧
    (∀ x ∈ M.OmegaX, ∀ y, y + M.h x ∈ M.Dz →
      L.d3 * ‖y‖ ^ 2 ≤ L.VB x y ∧ L.VB x y ≤ L.d4 * ‖y‖ ^ 2 ∧
      L.dVBy x y (M.g x (y + M.h x) 0) ≤ -L.c3 * ‖y‖ ^ 2) ∧
    (∀ x ∈ M.Dx, ∀ y, y + M.h x ∈ M.Dz → ∀ ε > 0,
      L.dVS x (M.f x (y + M.h x) - M.f x (M.h x)) ≤ L.c4 * ‖x‖ * ‖y‖ ∧
      L.dVBx x y (M.f x (y + M.h x)) ≤ L.c5 * ‖y‖ ^ 2 + L.c6 * ‖x‖ * ‖y‖ ∧
      L.dVBy x y (M.g x (y + M.h x) ε - M.g x (y + M.h x) 0) ≤
        ε * (L.c7 * ‖y‖ ^ 2 + L.c8 * ‖x‖ * ‖y‖ + L.c9 * ‖y‖) ∧
      |L.dVBy x y (L.dh x (M.f x (y + M.h x)))| ≤
        L.c10 * ‖y‖ ^ 2 + L.c11 * ‖x‖ * ‖y‖ + L.c12 * ‖y‖) ∧
    ∀ ε > 0, ∀ p ∈ M.Dx ×ˢ M.Dz,
      ∃ w : ℝ → (Fin n → ℝ) × (Fin m → ℝ),
        w 0 = p ∧ M.IsSolution ε w ∧
        ∀ v : ℝ → (Fin n → ℝ) × (Fin m → ℝ),
          v 0 = p → M.IsSolution ε v → ∀ t ≥ 0, v t = w t

/-- **Practical stability of a singularly perturbed system.** Under the quasi-steady-state,
slow Lyapunov, boundary-layer Lyapunov and interconnection assumptions above, every sufficiently
fast full-system trajectory starting in the prescribed slow sublevel set stays in `OmegaX` and
obeys a class-`KL` bound around `(0, h 0)`. The residual bound tends to zero with the time-scale
parameter; unlike a Tikhonov conclusion, the estimate holds on the whole forward time interval.

Source: S. Waldherr and F. Allgöwer, "Network-level dynamics of diffusively coupled cells",
arXiv:1212.4270 (2012), Section 2.1, Assumptions 1–4, Lemma 1 and Theorem 1, equations (16)–(20). -/
theorem_wanted practical_stability {n m : ℕ} (M : Model n m) (L : LyapunovData n m)
    (hM : Assumptions M L) (gamma delta rho : ℝ) (hgamma : 0 < gamma) (hgamma1 : gamma < 1)
    (hdelta : 0 < delta) (hdelta1 : delta < 1) (hrho : 0 ≤ rho) (hrho1 : rho < 1) :
    ∃ epsilonStar > 0, ∃ beta : ℝ → ℝ → ℝ, ∃ mu : ℝ → ℝ,
      IsClassKL beta ∧
      (∀ epsilon > 0, 0 ≤ mu epsilon) ∧
      Tendsto mu (𝓝[>] 0) (𝓝 0) ∧
      ∀ epsilon, 0 < epsilon → epsilon < epsilonStar →
        ∀ w : ℝ → (Fin n → ℝ) × (Fin m → ℝ), M.IsSolution epsilon w →
          L.d2 * ‖(w 0).1‖ ^ 2 ≤ rho * L.D →
          (∀ t ≥ 0,
            ‖M.centeredState (w t)‖ ^ 2 ≤
              beta (‖M.centeredState (w 0)‖ ^ 2) t + mu epsilon) ∧
          ∀ t ≥ 0, (w t).1 ∈ M.OmegaX

end WantedExt.Biology.PracticalStabilitySingularPerturbationWanted
