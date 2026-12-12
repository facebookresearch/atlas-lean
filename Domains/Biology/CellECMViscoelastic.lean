/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Algebra.Ring.Periodic
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Shift
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Cell–ECM mechanical model with a linear viscoelastic constitutive law

This module defines spatial and temporal derivatives, the linear viscoelastic operator, cell and
ECM fluxes, traction stress, and tethering force:
`WantedExt.Biology.CellECMViscoelasticWanted.spaceDerivN`,
`WantedExt.Biology.CellECMViscoelasticWanted.spaceDeriv`,
`WantedExt.Biology.CellECMViscoelasticWanted.spaceDeriv2`,
`WantedExt.Biology.CellECMViscoelasticWanted.timeDeriv`,
`WantedExt.Biology.CellECMViscoelasticWanted.timeDeriv2`,
`WantedExt.Biology.CellECMViscoelasticWanted.viscoOp`,
`WantedExt.Biology.CellECMViscoelasticWanted.cellFlux`,
`WantedExt.Biology.CellECMViscoelasticWanted.ecmFlux`,
`WantedExt.Biology.CellECMViscoelasticWanted.tractionStress`,
`WantedExt.Biology.CellECMViscoelasticWanted.tetherForce`.

## Main results

`WantedExt.Biology.CellECMViscoelasticWanted.cell_ecm_viscoelastic_model` proves the closed
displacement equation, periodic derivatives, fluxes and stresses, six constitutive-law
specializations, and the endpoint-flux counterexample. It assumes nonnegative operator
coefficients, positive motility, haptotactic sensitivity, growth rate, traction and tethering
parameters, nonnegative traction saturation, `ell < L`, and `T > 0`. All four fields are smooth
on an open neighbourhood of the entire time strip, satisfy the cell, ECM, force-balance and
matrix equations, and are spatially periodic there for times in the closed interval.

The private proof helpers identify partial derivatives with Fréchet derivatives, preserve
smoothness, commute derivatives, differentiate equalities using unique derivatives on the
closed interval, commute the spatial derivative with the viscoelastic operator, and preserve
periodicity under iterated spatial differentiation:
`WantedExt.Biology.CellECMViscoelasticWanted.space_eq_fderiv`,
`WantedExt.Biology.CellECMViscoelasticWanted.time_eq_fderiv`,
`WantedExt.Biology.CellECMViscoelasticWanted.smooth_space`,
`WantedExt.Biology.CellECMViscoelasticWanted.smooth_time`,
`WantedExt.Biology.CellECMViscoelasticWanted.space_time`,
`WantedExt.Biology.CellECMViscoelasticWanted.diff_time`,
`WantedExt.Biology.CellECMViscoelasticWanted.diff_space`,
`WantedExt.Biology.CellECMViscoelasticWanted.deriv_eq_on_Icc`,
`WantedExt.Biology.CellECMViscoelasticWanted.time_eq_on_Icc`,
`WantedExt.Biology.CellECMViscoelasticWanted.visco_eq_on_Icc`,
`WantedExt.Biology.CellECMViscoelasticWanted.space_time2`,
`WantedExt.Biology.CellECMViscoelasticWanted.space_visco`,
`WantedExt.Biology.CellECMViscoelasticWanted.periodic_space`.

Source: C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models
of pattern and form in biological tissues: the role of stress–strain
constitutive equations", Bulletin of Mathematical Biology 83 (2021),
https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (1)–(9) and
Table 1; Section 3, equations (10)–(17); the model follows Murray, Oster and coworkers.
-/

open scoped ContDiff

@[expose] public section

namespace WantedExt.Biology.CellECMViscoelasticWanted

/-- Iterated `x`-derivative of order `k` of a time-space field, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDerivN : ℕ → (ℝ → ℝ → ℝ) → ℝ → ℝ → ℝ
  | 0, f => f
  | k + 1, f => fun t x => deriv (fun y => spaceDerivN k f t y) x

/-- First `x`-derivative `∂_x f`, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDeriv (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := spaceDerivN 1 f

/-- Second `x`-derivative `∂_{xx} f`, holding time fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def spaceDeriv2 (f : ℝ → ℝ → ℝ) : ℝ → ℝ → ℝ := spaceDerivN 2 f

/-- First time derivative `∂_t f` at `(t, x)`, holding space fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def timeDeriv (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ := deriv (fun s => f s x) t

/-- Second time derivative `∂_{tt} f` at `(t, x)`, holding space fixed.
A derivative that does not exist is taken as `0`. -/
noncomputable def timeDeriv2 (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  deriv (fun s => timeDeriv f s x) t

/-- Linear viscoelastic time operator `L_c = c₂ ∂_{tt} + c₁ ∂_t + c₀` applied to `f`.
A derivative that does not exist is taken as `0`. -/
noncomputable def viscoOp (c₂ c₁ c₀ : ℝ) (f : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  c₂ * timeDeriv2 f t x + c₁ * timeDeriv f t x + c₀ * f t x

/-- Cell flux `D ∂_x n - n (α ∂_x ρ + ∂_t u)`: diffusion, haptotaxis and advection.
A derivative that does not exist is taken as `0`. -/
noncomputable def cellFlux (D α : ℝ) (n ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  D * spaceDeriv n t x - n t x * (α * spaceDeriv ρ t x + timeDeriv u t x)

/-- ECM flux `ρ ∂_t u`: pure advection with the continuum velocity.
A derivative that does not exist is taken as `0`. -/
noncomputable def ecmFlux (ρ u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  ρ t x * timeDeriv u t x

/-- Cell traction stress `(τ n / (1 + λ n²)) (ρ + β ∂_{xx} ρ)`. The quotient is taken as `0` where
`1 + λ n² = 0`, which never happens for `λ ≥ 0`, and a derivative that does not exist as `0`. -/
noncomputable def tractionStress (τ lam β : ℝ) (n ρ : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  (τ * n t x / (1 + lam * (n t x) ^ 2)) * (ρ t x + β * spaceDeriv2 ρ t x)

/-- External tethering force `F = -s u` of the substratum. -/
noncomputable def tetherForce (s : ℝ) (u : ℝ → ℝ → ℝ) (t x : ℝ) : ℝ :=
  -s * u t x

private theorem space_eq_fderiv (f : ℝ → ℝ → ℝ) (t x : ℝ)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t, x)) :
    spaceDeriv f t x = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t, x) (0, 1) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt x
    ((hasDerivAt_const x t).prodMk (hasDerivAt_id x))).deriv

private theorem time_eq_fderiv (f : ℝ → ℝ → ℝ) (t x : ℝ)
    (hf : DifferentiableAt ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t, x)) :
    timeDeriv f t x = fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (t, x) (1, 0) := by
  exact (hf.hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_id t).prodMk (hasDerivAt_const t x))).deriv

private theorem smooth_space (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => spaceDeriv f p.1 p.2) U := by
  refine ((hf.fderiv_of_isOpen hU (by simp)).clm_apply
    (contDiffOn_const (c := ((0, 1) : ℝ × ℝ)))).congr ?_
  intro p hp
  exact (space_eq_fderiv f p.1 p.2
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)))

private theorem smooth_time (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U) :
    ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => timeDeriv f p.1 p.2) U := by
  refine ((hf.fderiv_of_isOpen hU (by simp)).clm_apply
    (contDiffOn_const (c := ((1, 0) : ℝ × ℝ)))).congr ?_
  intro p hp
  exact (time_eq_fderiv f p.1 p.2
    ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)))

private theorem space_time (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (t x : ℝ) (hp : (t, x) ∈ U) :
    spaceDeriv (timeDeriv f) t x = timeDeriv (spaceDeriv f) t x := by
  have hdd := ((hf.fderiv_of_isOpen hU (m := ∞) (by simp)).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)
  have hx : (fun p : ℝ × ℝ => spaceDeriv f p.1 p.2) =ᶠ[nhds (t, x)]
      (fun p => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (0, 1)) := by
    filter_upwards [hU.mem_nhds hp] with p hp
    exact space_eq_fderiv f p.1 p.2
      ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  have ht : (fun p : ℝ × ℝ => timeDeriv f p.1 p.2) =ᶠ[nhds (t, x)]
      (fun p => fderiv ℝ (fun q : ℝ × ℝ => f q.1 q.2) p (1, 0)) := by
    filter_upwards [hU.mem_nhds hp] with p hp
    exact time_eq_fderiv f p.1 p.2
      ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp))
  rw [space_eq_fderiv _ t x (((smooth_time f U hU hf).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)),
    time_eq_fderiv _ t x (((smooth_space f U hU hf).contDiffAt
    (hU.mem_nhds hp)).differentiableAt (by simp)), ht.fderiv_eq, hx.fderiv_eq]
  simpa [fderiv_clm_apply hdd (differentiableAt_const _)] using
    (hf.contDiffAt (hU.mem_nhds hp)).isSymmSndFDerivAt (by simp) (0, 1) (1, 0)

private theorem diff_time (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (t x : ℝ) (hp : (t, x) ∈ U) : DifferentiableAt ℝ (fun t => f t x) t := by
  have hline : DifferentiableAt ℝ (fun s : ℝ => (s, x)) t :=
    differentiableAt_id.prodMk (differentiableAt_const x)
  exact ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).comp t hline

private theorem diff_space (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (t x : ℝ) (hp : (t, x) ∈ U) : DifferentiableAt ℝ (f t) x := by
  exact ((hf.contDiffAt (hU.mem_nhds hp)).differentiableAt (by simp)).comp x
    ((differentiableAt_const t).prodMk differentiableAt_id)

private theorem deriv_eq_on_Icc (f g : ℝ → ℝ) (T : ℝ) (hT : 0 < T)
    (heq : Set.EqOn f g (Set.Icc 0 T)) (t : ℝ) (ht : t ∈ Set.Icc 0 T)
    (hf : DifferentiableAt ℝ f t) (hg : DifferentiableAt ℝ g t) :
    deriv f t = deriv g t := by
  rw [← hf.derivWithin (uniqueDiffOn_Icc hT t ht),
    ← hg.derivWithin (uniqueDiffOn_Icc hT t ht)]
  exact derivWithin_congr heq (heq ht)

private theorem time_eq_on_Icc (f g : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (T : ℝ) (hT : 0 < T)
    (hsub : Set.prod (Set.Icc 0 T) Set.univ ⊆ U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = g t x)
    (t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) : timeDeriv f t x = timeDeriv g t x := by
  exact deriv_eq_on_Icc (fun t => f t x) (fun t => g t x) T hT
    (fun t ht => heq t ht x) t ht
    (diff_time f U hU hf t x (hsub ⟨ht, Set.mem_univ x⟩))
    (diff_time g U hU hg t x (hsub ⟨ht, Set.mem_univ x⟩))

private theorem visco_eq_on_Icc (f g : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (T : ℝ) (hT : 0 < T)
    (hsub : Set.prod (Set.Icc 0 T) Set.univ ⊆ U)
    (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (hg : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => g p.1 p.2) U)
    (heq : ∀ t ∈ Set.Icc 0 T, ∀ x, f t x = g t x)
    (c₂ c₁ c₀ t : ℝ) (ht : t ∈ Set.Icc 0 T) (x : ℝ) :
    viscoOp c₂ c₁ c₀ f t x = viscoOp c₂ c₁ c₀ g t x := by
  have hfirst := time_eq_on_Icc f g U hU T hT hsub hf hg heq
  have hsecond : timeDeriv2 f t x = timeDeriv2 g t x :=
    time_eq_on_Icc (timeDeriv f) (timeDeriv g) U hU T hT hsub
      (smooth_time f U hU hf) (smooth_time g U hU hg) hfirst t ht x
  simp only [viscoOp, hfirst t ht x, hsecond, heq t ht x]

private theorem space_time2 (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (t x : ℝ) (hp : (t, x) ∈ U) :
    spaceDeriv (timeDeriv2 f) t x = timeDeriv2 (spaceDeriv f) t x := by
  change spaceDeriv (timeDeriv (timeDeriv f)) t x = timeDeriv (timeDeriv (spaceDeriv f)) t x
  rw [space_time (timeDeriv f) U hU (smooth_time f U hU hf) t x hp]
  apply Filter.EventuallyEq.deriv_eq
  have hmap : ContinuousAt (fun s : ℝ => (s, x)) t := by fun_prop
  filter_upwards [hmap.preimage_mem_nhds (hU.mem_nhds hp)] with s hs
  exact space_time f U hU hf s x hs

private theorem space_visco (f : ℝ → ℝ → ℝ) (U : Set (ℝ × ℝ))
    (hU : IsOpen U) (hf : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2) U)
    (c₂ c₁ c₀ t x : ℝ) (hp : (t, x) ∈ U) :
    spaceDeriv (viscoOp c₂ c₁ c₀ f) t x = viscoOp c₂ c₁ c₀ (spaceDeriv f) t x := by
  have hd := diff_space f U hU hf t x hp
  have hd₁ := diff_space (timeDeriv f) U hU (smooth_time f U hU hf) t x hp
  have hd₂ := diff_space (timeDeriv2 f) U hU
    (smooth_time (timeDeriv f) U hU (smooth_time f U hU hf)) t x hp
  have hsum := (((hd₂.hasDerivAt.const_mul c₂).add
    (hd₁.hasDerivAt.const_mul c₁)).add (hd.hasDerivAt.const_mul c₀)).deriv
  change spaceDeriv (viscoOp c₂ c₁ c₀ f) t x =
    c₂ * spaceDeriv (timeDeriv2 f) t x + c₁ * spaceDeriv (timeDeriv f) t x +
    c₀ * spaceDeriv f t x at hsum
  rw [hsum, space_time2 f U hU hf t x hp, space_time f U hU hf t x hp]
  rfl

private theorem periodic_space (f : ℝ → ℝ → ℝ) (p t : ℝ)
    (h : Function.Periodic (f t) p) (k : ℕ) : Function.Periodic (spaceDerivN k f t) p := by
  induction k with
  | zero => exact h
  | succ k ih =>
    intro x
    change deriv (spaceDerivN k f t) (x + p) = deriv (spaceDerivN k f t) x
    simpa only [deriv_comp_add_const] using congrArg (fun g : ℝ → ℝ => deriv g x) ih.funext

/-- **Viscoelastic cell–ECM model on a circle: closed equation and periodicity.** On `x ∈ [ell, L]`
and `t ∈ [0, T]` with `T > 0`, `n` and `ρ` are the normalized cell and ECM densities and `u` is the
displacement of the cell–ECM continuum. The generic four-parameter linear viscoelastic law
`L_a[σ] = L_b[ε]` with nonnegative coefficients contains the linear elastic, viscous, Kelvin–Voigt,
Maxwell, standard-linear-solid and Jeffrey laws; the source requires a positive elastic modulus and
viscosity (`E > 0`, `η > 0`), so each specialization assumes strict positivity of its moduli and
viscosities. Cells diffuse with motility `D > 0`, move up ECM gradients with haptotactic sensitivity
`α > 0`, are advected with the continuum velocity `∂_t u`, and grow logistically with rate `r > 0`;
the ECM is advected. At low Reynolds number the force balance `∂_x (σ_c + σ_m) + ρ F = 0` holds with
cell traction stress `σ_c` (traction parameter `τ > 0`, `λ ≥ 0`), tethering force `F = -s u`
(`s > 0`) and matrix stress `σ_m` satisfying `L_a[σ_m] = L_b[∂_x u]`; applying `L_a` to the force
balance gives the closed equation `L_b[∂_{xx} u] = L_a[s ρ u - ∂_x σ_c]`. The fields are smooth on
an open neighbourhood `U` of `[0, T] × ℝ` and periodic in `x` with period `L - ell` for
`t ∈ [0, T]`, i.e. the problem is posed on a circle of length `L - ell`, so all `x`-derivatives,
both fluxes and the total stress are periodic. The matrix stress is recorded as periodic in `x` as
part of that circle formulation. Mere endpoint equalities for `n`, `∂_x n`, `ρ`, `∂_{xx} ρ`, `u`,
`∂_x u` do not imply periodic fluxes, as the fields `n = 1`, `u = 0`, `ρ = 1 + x (1 - x)` on
`[0, 1]` show, correcting the printed boundary conditions (17).

Source: C. Villa, M. A. J. Chaplain, A. Gerisch, T. Lorenzi, "Mechanical models
of pattern and form in biological tissues: the role of stress–strain
constitutive equations", Bulletin of Mathematical Biology 83 (2021),
https://doi.org/10.1007/s11538-021-00912-5, Section 2.2, equations (1)–(9) and
Table 1; Section 3, equations (10)–(17); the model follows Murray, Oster and coworkers. -/
public theorem cell_ecm_viscoelastic_model
    (a₂ a₁ a₀ b₂ b₁ b₀ : ℝ)
    (ha₂ : 0 ≤ a₂) (ha₁ : 0 ≤ a₁) (ha₀ : 0 ≤ a₀)
    (hb₂ : 0 ≤ b₂) (hb₁ : 0 ≤ b₁) (hb₀ : 0 ≤ b₀)
    (D α r τ lam β s : ℝ)
    (hD : 0 < D) (hα : 0 < α) (hr : 0 < r) (hτ : 0 < τ) (hlam : 0 ≤ lam)
    (hs : 0 < s)
    (ell L : ℝ) (hℓL : ell < L)
    (T : ℝ) (hT : 0 < T)
    (U : Set (ℝ × ℝ)) (hUopen : IsOpen U)
    (hUsub : Set.prod (Set.Icc 0 T) Set.univ ⊆ U)
    (n ρ u σm : ℝ → ℝ → ℝ)
    (hn : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => n p.1 p.2) U)
    (hρ : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => ρ p.1 p.2) U)
    (hu : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => u p.1 p.2) U)
    (hσm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => σm p.1 p.2) U)
    (hCell : ∀ t ∈ Set.Icc 0 T, ∀ x, timeDeriv n t x =
      spaceDeriv (fun t x => cellFlux D α n ρ u t x) t x
        + r * n t x * (1 - n t x))
    (hECM : ∀ t ∈ Set.Icc 0 T, ∀ x, timeDeriv ρ t x =
      -spaceDeriv (fun t x => ecmFlux ρ u t x) t x)
    (hForce : ∀ t ∈ Set.Icc 0 T, ∀ x, spaceDeriv
        (fun t x => tractionStress τ lam β n ρ t x + σm t x) t x
        + ρ t x * tetherForce s u t x = 0)
    (hMatrix : ∀ t ∈ Set.Icc 0 T, ∀ x, viscoOp a₂ a₁ a₀ σm t x
      = viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv u t x) t x)
    (hnPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (n t) (L - ell))
    (hρPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (ρ t) (L - ell))
    (huPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (u t) (L - ell))
    (hσmPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (σm t) (L - ell))
    :
    (∀ t ∈ Set.Icc 0 T, ∀ x, viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv2 u t x) t x =
      viscoOp a₂ a₁ a₀ (fun t x => s * ρ t x * u t x
        - spaceDeriv (fun t x => tractionStress τ lam β n ρ t x) t x) t x)
    ∧ (∀ k, ∀ t ∈ Set.Icc 0 T, Function.Periodic (spaceDerivN k n t) (L - ell)
      ∧ Function.Periodic (spaceDerivN k ρ t) (L - ell)
      ∧ Function.Periodic (spaceDerivN k u t) (L - ell))
    ∧ (∀ t ∈ Set.Icc 0 T, Function.Periodic (fun x => cellFlux D α n ρ u t x) (L - ell)
      ∧ Function.Periodic (fun x => ecmFlux ρ u t x) (L - ell))
    ∧ (∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun x => tractionStress τ lam β n ρ t x) (L - ell)
      ∧ Function.Periodic
        (fun x => tractionStress τ lam β n ρ t x + σm t x) (L - ell))
    ∧ (∀ (E : ℝ) (hE : 0 < E), 0 ≤ E ∧ ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
      (viscoOp 0 0 1 σ t x = viscoOp 0 0 E ε t x) ↔ (σ t x = E * ε t x))
    ∧ (∀ (η : ℝ) (hη : 0 < η), 0 ≤ η ∧ ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
      (viscoOp 0 0 1 σ t x = viscoOp 0 η 0 ε t x)
        ↔ (σ t x = η * timeDeriv ε t x))
    ∧ (∀ (E η : ℝ) (hE : 0 < E) (hη : 0 < η), 0 ≤ E ∧ 0 ≤ η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 0 1 σ t x = viscoOp 0 η E ε t x) ↔
          (σ t x = E * ε t x + η * timeDeriv ε t x))
    ∧ (∀ (E η : ℝ) (hE : 0 < E) (hη : 0 < η), 0 ≤ 1 / E ∧ 0 ≤ 1 / η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 / E) (1 / η) σ t x = viscoOp 0 1 0 ε t x) ↔
          ((1 / E) * timeDeriv σ t x + σ t x / η = timeDeriv ε t x))
    ∧ (∀ (E₁ E₂ η : ℝ) (hE₁ : 0 < E₁) (hE₂ : 0 < E₂) (hη : 0 < η),
      0 ≤ 1 / E₂ ∧ 0 ≤ (1 / η) * (1 + E₁ / E₂) ∧ 0 ≤ E₁ / η ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 / E₂) ((1 / η) * (1 + E₁ / E₂)) σ t x
          = viscoOp 0 1 (E₁ / η) ε t x) ↔
          ((1 / E₂) * timeDeriv σ t x + (1 / η) * (1 + E₁ / E₂) * σ t x
            = timeDeriv ε t x + (E₁ / η) * ε t x))
    ∧ (∀ (E η₁ η₂ : ℝ) (hE : 0 < E) (hη₁ : 0 < η₁) (hη₂ : 0 < η₂),
      0 ≤ 1 + η₁ / η₂ ∧ 0 ≤ E / η₂ ∧ 0 ≤ η₁ ∧ 0 ≤ E ∧
      ∀ (σ ε : ℝ → ℝ → ℝ) (t x : ℝ),
        (viscoOp 0 (1 + η₁ / η₂) (E / η₂) σ t x
          = viscoOp η₁ E 0 ε t x) ↔
          ((1 + η₁ / η₂) * timeDeriv σ t x + (E / η₂) * σ t x
            = η₁ * timeDeriv2 ε t x + E * timeDeriv ε t x))
    ∧ (let n₀ : ℝ → ℝ → ℝ := fun _ _ => 1
      let u₀ : ℝ → ℝ → ℝ := fun _ _ => 0
      let ρ₀ : ℝ → ℝ → ℝ := fun _ x => 1 + x * (1 - x)
      (∀ t, n₀ t 0 = n₀ t 1 ∧ spaceDeriv n₀ t 0 = spaceDeriv n₀ t 1
        ∧ ρ₀ t 0 = ρ₀ t 1 ∧ spaceDeriv2 ρ₀ t 0 = spaceDeriv2 ρ₀ t 1
        ∧ u₀ t 0 = u₀ t 1 ∧ spaceDeriv u₀ t 0 = spaceDeriv u₀ t 1)
      ∧ (∀ t, spaceDeriv ρ₀ t 0 = 1 ∧ spaceDeriv ρ₀ t 1 = -1)
      ∧ ∀ t, n₀ t 0 * (α * spaceDeriv ρ₀ t 0)
        ≠ n₀ t 1 * (α * spaceDeriv ρ₀ t 1))
    := by
  have _ := ha₂
  have _ := ha₁
  have _ := ha₀
  have _ := hb₂
  have _ := hb₁
  have _ := hb₀
  have _ := hD
  have _ := hr
  have hux := smooth_space u U hUopen hu
  have hρx := smooth_space ρ U hUopen hρ
  have hρxx := smooth_space (spaceDeriv ρ) U hUopen hρx
  have hc : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => tractionStress τ lam β n ρ p.1 p.2) U := by
    apply ((contDiffOn_const.mul hn).div
      (contDiffOn_const.add (contDiffOn_const.mul (hn.pow 2))) ?_).mul
      (hρ.add (contDiffOn_const.mul hρxx))
    intro p _
    have hnonneg := mul_nonneg hlam (sq_nonneg (n p.1 p.2))
    exact ne_of_gt (by linarith : 0 < 1 + lam * n p.1 p.2 ^ 2)
  have hcx := smooth_space (tractionStress τ lam β n ρ) U hUopen hc
  have hσx := smooth_space σm U hUopen hσm
  have hright : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => s * ρ p.1 p.2 * u p.1 p.2 -
      spaceDeriv (tractionStress τ lam β n ρ) p.1 p.2) U :=
    ((contDiffOn_const.mul hρ).mul hu).sub hcx
  have hforce : ∀ t ∈ Set.Icc 0 T, ∀ x, spaceDeriv σm t x =
      s * ρ t x * u t x - spaceDeriv (tractionStress τ lam β n ρ) t x := by
    intro t ht x
    have hp : (t, x) ∈ U := hUsub ⟨ht, Set.mem_univ x⟩
    have hadd := ((diff_space (tractionStress τ lam β n ρ) U hUopen hc t x hp).hasDerivAt.add
      (diff_space σm U hUopen hσm t x hp).hasDerivAt).deriv
    change spaceDeriv (fun t x => tractionStress τ lam β n ρ t x + σm t x) t x =
      spaceDeriv (tractionStress τ lam β n ρ) t x + spaceDeriv σm t x at hadd
    have h := hForce t ht x
    rw [hadd] at h
    dsimp only [tetherForce] at h
    nlinarith
  have hclosed : ∀ t ∈ Set.Icc 0 T, ∀ x,
      viscoOp b₂ b₁ b₀ (fun t x => spaceDeriv2 u t x) t x =
        viscoOp a₂ a₁ a₀ (fun t x => s * ρ t x * u t x -
          spaceDeriv (tractionStress τ lam β n ρ) t x) t x := by
    intro t ht x
    have hp : (t, x) ∈ U := hUsub ⟨ht, Set.mem_univ x⟩
    have h := congrArg (fun f : ℝ → ℝ => deriv f x) (funext (hMatrix t ht))
    change spaceDeriv (viscoOp a₂ a₁ a₀ σm) t x =
      spaceDeriv (viscoOp b₂ b₁ b₀ (spaceDeriv u)) t x at h
    rw [space_visco σm U hUopen hσm a₂ a₁ a₀ t x hp,
      space_visco (spaceDeriv u) U hUopen hux b₂ b₁ b₀ t x hp] at h
    exact h.symm.trans (visco_eq_on_Icc (spaceDeriv σm)
      (fun t x => s * ρ t x * u t x - spaceDeriv (tractionStress τ lam β n ρ) t x)
      U hUopen T hT hUsub hσx hright hforce a₂ a₁ a₀ t ht x)
  have hders : ∀ k, ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (spaceDerivN k n t) (L - ell) ∧
      Function.Periodic (spaceDerivN k ρ t) (L - ell) ∧
      Function.Periodic (spaceDerivN k u t) (L - ell) := by
    intro k t ht
    exact ⟨periodic_space n (L - ell) t (hnPer t ht) k,
      periodic_space ρ (L - ell) t (hρPer t ht) k,
      periodic_space u (L - ell) t (huPer t ht) k⟩
  have hutPer : ∀ t ∈ Set.Icc 0 T, Function.Periodic (timeDeriv u t) (L - ell) := by
    intro t ht x
    exact deriv_eq_on_Icc (fun t => u t (x + (L - ell))) (fun t => u t x) T hT
      (fun t ht => huPer t ht x) t ht
      (diff_time u U hUopen hu t (x + (L - ell)) (hUsub ⟨ht, Set.mem_univ _⟩))
      (diff_time u U hUopen hu t x (hUsub ⟨ht, Set.mem_univ _⟩))
  have hflux : ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun x => cellFlux D α n ρ u t x) (L - ell) ∧
      Function.Periodic (fun x => ecmFlux ρ u t x) (L - ell) := by
    intro t ht
    constructor
    · intro x
      simp only [cellFlux, (hders 1 t ht).1 x, (hders 1 t ht).2.1 x,
        hnPer t ht x, hutPer t ht x, spaceDeriv]
    · intro x
      simp only [ecmFlux, hρPer t ht x, hutPer t ht x]
  have hstress : ∀ t ∈ Set.Icc 0 T,
      Function.Periodic (fun x => tractionStress τ lam β n ρ t x) (L - ell) ∧
      Function.Periodic (fun x => tractionStress τ lam β n ρ t x + σm t x) (L - ell) := by
    intro t ht
    have hp : Function.Periodic (fun x => tractionStress τ lam β n ρ t x) (L - ell) := by
      intro x
      simp only [tractionStress, spaceDeriv2, hnPer t ht x, hρPer t ht x,
        (hders 2 t ht).2.1 x]
    exact ⟨hp, hp.add (hσmPer t ht)⟩
  refine ⟨hclosed, hders, hflux, hstress, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro E hE
    refine ⟨hE.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, one_mul]
  · intro η hη
    refine ⟨hη.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, add_zero, one_mul]
  · intro E η hE hη
    refine ⟨hE.le, hη.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, add_zero, one_mul, add_comm]
  · intro E η hE hη
    refine ⟨one_div_nonneg.mpr hE.le, one_div_nonneg.mpr hη.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, add_zero, one_mul, div_eq_mul_inv,
      mul_comm (η⁻¹) (σ t x)]
  · intro E₁ E₂ η hE₁ hE₂ hη
    refine ⟨one_div_nonneg.mpr hE₂.le,
      mul_nonneg (one_div_nonneg.mpr hη.le)
        (add_nonneg zero_le_one (div_nonneg hE₁.le hE₂.le)),
      div_nonneg hE₁.le hη.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, one_mul]
  · intro E η₁ η₂ hE hη₁ hη₂
    refine ⟨add_nonneg zero_le_one (div_nonneg hη₁.le hη₂.le),
      div_nonneg hE.le hη₂.le, hη₁.le, hE.le, ?_⟩
    intro σ ε t x
    simp only [viscoOp, zero_mul, zero_add, add_zero]
  · have hρ₀ : ∀ t x : ℝ, spaceDeriv (fun _ x => 1 + x * (1 - x)) t x = 1 - 2 * x := by
      intro t x
      change deriv (fun x : ℝ => 1 + x * (1 - x)) x = 1 - 2 * x
      have h := (((hasDerivAt_id x).mul ((hasDerivAt_const x 1).sub
        (hasDerivAt_id x))).const_add 1).deriv
      change deriv (fun x : ℝ => 1 + x * (1 - x)) x = 1 * (1 - x) + x * (0 - 1) at h
      rw [h]
      ring
    have hρ₀₂ : ∀ t x : ℝ, spaceDeriv2 (fun _ x => 1 + x * (1 - x)) t x = -2 := by
      intro t x
      change deriv (fun y => spaceDeriv (fun _ x => 1 + x * (1 - x)) t y) x = -2
      simp_rw [hρ₀]
      have h := ((hasDerivAt_const x 1).sub ((hasDerivAt_id x).const_mul 2)).deriv
      exact h.trans (by norm_num)
    dsimp only
    refine ⟨?_, ?_, ?_⟩
    · intro t
      simp only [spaceDeriv, spaceDerivN, deriv_const, hρ₀₂]
      norm_num
    · intro t
      rw [hρ₀, hρ₀]
      norm_num
    · intro t
      rw [hρ₀, hρ₀]
      nlinarith

end WantedExt.Biology.CellECMViscoelasticWanted
