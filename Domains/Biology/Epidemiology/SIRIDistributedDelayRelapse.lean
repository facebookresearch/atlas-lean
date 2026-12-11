/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Epidemiology.NextGenerationMatrix
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.LinearAlgebra.Matrix.Notation
public import Mathlib.Analysis.Calculus.Deriv.Slope
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# SIRI equilibria with distributed delay and relapse

A normalized delay kernel disappears from the constant-solution equations, but not from the
trajectory equation. Eliminating the recovered and susceptible coordinates gives the scalar
balance `β * f(s, i) / i = k` for `i > 0`, with `s = (Λ − k i)/μ` and effective removal rate `k`.
On the feasible interval `0 < i ≤ Λ/k`, the left-hand side decreases strictly in `i` and crosses
`k` exactly once above threshold.

Source: A. Elazzouzi, A. Lamrani Alaoui, M. Tilioua and D. F. M. Torres, *Analysis of a SIRI
Epidemic Model with Distributed Delay and Relapse*, Stat. Optim. Inf. Comput. 7 (2019), 545–557,
doi:10.19139/soic-2310-5070-831, equation (1), Theorem 2 and Lemma 1. The continuity on the
closed quadrant used at the endpoint of Lemma 1's intermediate-value argument is explicit here.
-/

@[expose] public section

open Set Filter
open scoped Topology

namespace Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse

/-- The recruitment, natural death, transmission and recovery rates are positive; disease death
and relapse rates are nonnegative. Rates are ordered as `Λ, μ, β, c, γ, δ` (Table 1). -/
structure Rates where
  Λ : ℝ
  μ : ℝ
  β : ℝ
  c : ℝ
  γ : ℝ
  δ : ℝ
  recruitment_pos : 0 < Λ
  death_pos : 0 < μ
  transmission_pos : 0 < β
  diseaseDeath_nonneg : 0 ≤ c
  recovery_pos : 0 < γ
  relapse_nonneg : 0 ≤ δ

/-- A continuous nonnegative delay density on `[0,h]`, with `h > 0` and integral one (§2).
Values of the real-valued extension outside the delay window are not used. -/
structure Kernel where
  h : ℝ
  density : ℝ → ℝ
  horizon_pos : 0 < h
  continuousOn : ContinuousOn density (Icc 0 h)
  nonneg : ∀ τ ∈ Icc 0 h, 0 ≤ density τ
  normalized : (∫ τ in 0..h, density τ) = 1

/-- Incidence as in §3 (H1)–(H3): nonnegative on the closed quadrant, zero on its axes,
strictly increasing in susceptibles for positive infectives, nondecreasing in infectives,
and with bounded, nonincreasing incidence per infective. It is `C¹` in the interior. We make
continuity up to the axes explicit; no smooth extension across the axes is required. -/
structure IsIncidence (f : ℝ × ℝ → ℝ) : Prop where
  continuousOn : ContinuousOn f (Ici 0 ×ˢ Ici 0)
  smooth : ContDiffOn ℝ 1 f (Ioi 0 ×ˢ Ioi 0)
  nonneg : ∀ s ≥ 0, ∀ i ≥ 0, 0 ≤ f (s, i)
  zero_left : ∀ i ≥ 0, f (0, i) = 0
  zero_right : ∀ s ≥ 0, f (s, 0) = 0
  susceptible : ∀ i > 0, StrictMonoOn (fun s => f (s, i)) (Ici 0)
  infective : ∀ s ≥ 0, MonotoneOn (fun i => f (s, i)) (Ioi 0)
  ratio_anti : ∀ s ≥ 0, AntitoneOn (fun i => f (s, i) / i) (Ioi 0)
  ratio_bdd : ∀ s ≥ 0, BddAbove ((fun i => f (s, i) / i) '' Ioi 0)

/-- The compartments `(susceptible, infective, recovered)`, in that order. -/
abbrev State := ℝ × ℝ × ℝ

/-- Equation (1)'s vector field for a given infection flow `b`:
`(Λ − μs − b, b − (μ+c+γ)i + δr, γi − (μ+δ)r)`. -/
def field (p : Rates) (x : State) (b : ℝ) : State :=
  (p.Λ - p.μ * x.1 - b, b - (p.μ + p.c + p.γ) * x.2.1 + p.δ * x.2.2,
    p.γ * x.2.1 - (p.μ + p.δ) * x.2.2)

/-- Delayed infection flow `β ∫₀ʰ g(τ) f(s(t),i(t−τ)) dτ` in equation (1). -/
noncomputable def flow (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : ℝ → State) (t : ℝ) : ℝ :=
  p.β * ∫ τ in 0..K.h, K.density τ * f ((x t).1, (x (t - τ)).2.1)

/-- A trajectory is continuous from `−h` onward and has derivative given by equation (1) on
`[0,∞)`, with the right derivative at zero. Its restriction to `[-h,0]` is its history. -/
def IsSolution (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : ℝ → State) : Prop :=
  ContinuousOn x (Ici (-K.h)) ∧ ∀ t ≥ 0,
    HasDerivWithinAt x (field p (x t) (flow p K f x t)) (Ici 0) t

/-- An equilibrium has all three flows at balance: evaluate the field at `β f(s,i)` and set
it equal to zero. For normalized delay kernels this is equivalent to a constant solution. -/
def IsEquilibrium (p : Rates) (f : ℝ × ℝ → ℝ) (x : State) : Prop :=
  field p x (p.β * f (x.1, x.2.1)) = 0

@[simp] theorem flow_const (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : State) (t : ℝ) :
    flow p K f (fun _ => x) t = p.β * f (x.1, x.2.1) := by
  simp [flow, intervalIntegral.integral_mul_const, K.normalized]

theorem isSolution_const_iff (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : State) :
    IsSolution p K f (fun _ => x) ↔ IsEquilibrium p f x := by
  constructor
  · intro h
    have he := (uniqueDiffWithinAt_Ici (0 : ℝ)).eq_deriv _ (h.2 0 le_rfl)
      (hasDerivWithinAt_const _ _ x)
    simpa [IsEquilibrium] using he
  · intro he
    refine ⟨continuousOn_const, fun t _ => ?_⟩
    have hu := show field p x (p.β * f (x.1, x.2.1)) = 0 from he
    rw [flow_const, hu]
    exact hasDerivWithinAt_const _ _ _

/-- The disease-free equilibrium `(Λ/μ,0,0)` of equation (2). -/
noncomputable def diseaseFree (p : Rates) : State := (p.Λ / p.μ, 0, 0)

theorem diseaseFree_isEquilibrium (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f) :
    IsEquilibrium p f (diseaseFree p) := by
  have h := hf.zero_right _ (div_pos p.recruitment_pos p.death_pos).le
  simp [IsEquilibrium, diseaseFree, field, h, p.death_pos.ne', mul_comm p.μ]

/-- Effective removal `k = μ+c+γ − δγ/(μ+δ)` after accounting for relapse (§4.1). -/
noncomputable def removal (p : Rates) : ℝ := p.μ + p.c + p.γ - p.δ * p.γ / (p.μ + p.δ)

private theorem exit_pos (p : Rates) : 0 < p.μ + p.δ := add_pos_of_pos_of_nonneg p.death_pos
  p.relapse_nonneg

theorem removal_mul (p : Rates) : removal p * (p.μ + p.δ) =
    (p.μ + p.δ) * (p.μ + p.c + p.γ) - p.δ * p.γ := by
  unfold removal
  field_simp [(exit_pos p).ne']

theorem removal_pos (p : Rates) : 0 < removal p := by
  have h : 0 < removal p * (p.μ + p.δ) := by
    rw [removal_mul]
    nlinarith [mul_pos (exit_pos p) (add_pos_of_pos_of_nonneg p.death_pos p.diseaseDeath_nonneg),
      mul_pos p.death_pos p.recovery_pos]
  exact pos_of_mul_pos_left h (exit_pos p).le

/-- Basic reproduction number: linearized incidence `β ∂ᵢf(Λ/μ,0)` divided by the effective
removal rate. The partial derivative is taken from the nonnegative side (Theorem 2). -/
noncomputable def reproductionNumber (p : Rates) (f : ℝ × ℝ → ℝ) : ℝ :=
  p.β * derivWithin (fun i => f ((diseaseFree p).1, i)) (Ici 0) 0 / removal p

theorem reproductionNumber_eq (p : Rates) (f : ℝ × ℝ → ℝ) : reproductionNumber p f =
    p.β * (p.μ + p.δ) * derivWithin (fun i => f ((diseaseFree p).1, i)) (Ici 0) 0 /
      ((p.μ + p.δ) * (p.μ + p.c + p.γ) - p.δ * p.γ) := by
  rw [← removal_mul]
  unfold reproductionNumber
  field_simp [(removal_pos p).ne', (exit_pos p).ne']

/-- For each `s ≥ 0`, the right derivative of incidence at zero exists and equals the supremum
of the per-infective incidences `f(s,i)/i` for `i > 0`, by (H2) and (H3) in §3. -/
theorem hasDerivWithinAt_incidence {f : ℝ × ℝ → ℝ} (hf : IsIncidence f) {s : ℝ} (hs : 0 ≤ s) :
    HasDerivWithinAt (fun i => f (s, i)) (sSup ((fun i => f (s, i) / i) '' Ioi 0)) (Ici 0) 0 := by
  let q := fun i : ℝ => f (s, i) / i
  let A := q '' Ioi 0
  have ht : Tendsto q (𝓝[>] 0) (𝓝 (sSup A)) := by
    refine tendsto_order.2 ⟨fun a ha => ?_, fun b hb => ?_⟩
    · obtain ⟨_, ⟨j, hj, rfl⟩, haj⟩ := exists_lt_of_lt_csSup
        ((nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image q) ha
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hj)]
        with i hi hij
      exact haj.trans_le (hf.ratio_anti s hs hi hj hij.le)
    · filter_upwards [self_mem_nhdsWithin] with i hi
      exact (le_csSup (hf.ratio_bdd s hs) ⟨i, hi, rfl⟩).trans_lt hb
  have hd : HasDerivWithinAt (fun i => f (s, i)) (sSup A) (Ioi 0) 0 := by
    rw [hasDerivWithinAt_iff_tendsto_slope' (by simp)]
    have he : slope (fun i => f (s, i)) 0 = q := by
      funext i
      simp [slope_def_field, hf.zero_right s hs, q]
    rw [he]
    exact ht
  exact hd.Ici_of_Ioi

theorem derivWithin_eq_sSup {f : ℝ × ℝ → ℝ} (hf : IsIncidence f) {s : ℝ} (hs : 0 ≤ s) :
    derivWithin (fun i => f (s, i)) (Ici 0) 0 = sSup ((fun i => f (s, i) / i) '' Ioi 0) :=
  (hasDerivWithinAt_incidence hf hs).derivWithin (uniqueDiffWithinAt_Ici 0)

open Matrix MathlibExt.Biology.Epidemiology

/-- The quotient in Theorem 2 is the spectral radius of the actual two-compartment
next-generation matrix `F V⁻¹`. The new-infection row is `(β ∂ᵢf,0)`; the off-diagonal
transfer entries are `−δ` and `−γ`, as follows from the signs in equation (1). -/
theorem reproductionNumber_eq_nextGeneration (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f) :
    reproductionNumber p f = NextGenerationMatrix.R0
      !![p.β * derivWithin (fun i => f ((diseaseFree p).1, i)) (Ici 0) 0, 0; 0, 0]
      !![p.μ + p.c + p.γ, -p.δ; -p.γ, p.μ + p.δ] := by
  let k := removal p
  let a := p.β * derivWithin (fun i => f ((diseaseFree p).1, i)) (Ici 0) 0
  let r := a / k
  let q := r * p.δ / (p.μ + p.δ)
  let V := !![p.μ + p.c + p.γ, -p.δ; -p.γ, p.μ + p.δ]
  let F := !![a, 0; 0, 0]
  let M := !![r, q; (0 : ℝ), 0]
  have hdet : 0 < V.det := by
    have h := mul_pos (removal_pos p) (exit_pos p)
    rw [removal_mul] at h
    rw [show V.det = _ from Matrix.det_fin_two_of ..]
    linarith only [h]
  have hkr : r * k = a := div_mul_cancel₀ _ (removal_pos p).ne'
  have h₁ : r * (p.μ + p.c + p.γ) + q * -p.γ = a := by
    rw [← hkr]
    dsimp only [q, k, removal]
    ring
  have h₂ : r * -p.δ + q * (p.μ + p.δ) = 0 := by
    dsimp only [q]
    rw [div_mul_cancel₀ _ (exit_pos p).ne']; ring
  have hMV : M * V = F := by
    dsimp only [M, V, F]
    rw [Matrix.mul_fin_two, h₁, h₂]
    simp only [zero_mul, add_zero]
  have hM : F * V⁻¹ = M := by
    rw [← hMV, Matrix.mul_nonsing_inv_cancel_right _ _ (isUnit_iff_ne_zero.2 hdet.ne')]
  have h₀ : 0 ≤ (diseaseFree p).1 := (div_pos p.recruitment_pos p.death_pos).le
  have hnonneg : 0 ≤ derivWithin (fun i => f ((diseaseFree p).1, i)) (Ici 0) 0 := by
    rw [derivWithin_eq_sSup hf h₀]
    exact (div_nonneg (hf.nonneg _ h₀ 1 zero_le_one) zero_le_one).trans <|
      le_csSup (hf.ratio_bdd _ h₀) ⟨1, zero_lt_one, rfl⟩
  have hr : 0 ≤ r := div_nonneg (mul_nonneg p.transmission_pos.le hnonneg) (removal_pos p).le
  have hspec : spectrum ℂ (M.map (algebraMap ℝ ℂ)) = {(r : ℂ), 0} := by
    ext z
    rw [spectrum.mem_iff, Matrix.isUnit_iff_isUnit_det, Matrix.det_fin_two]
    by_cases hz : z = (r : ℂ) <;>
      simp [M, Matrix.sub_apply, Matrix.map_apply, Matrix.algebraMap_matrix_apply, mul_eq_zero,
        sub_eq_zero, hz]
  change r = (spectralRadius ℂ ((F * V⁻¹).map (algebraMap ℝ ℂ))).toReal
  rw [hM, spectralRadius_eq_of_unital, hspec, iSup_insert, iSup_singleton]
  simp [Real.norm_eq_abs, abs_of_nonneg hr]

/-- With `i` prescribed, the susceptible and recovered balance coordinates are
`(Λ−ki)/μ` and `γi/(μ+δ)` (§4.1, Lemma 1). -/
noncomputable def balanceState (p : Rates) (i : ℝ) : State :=
  ((p.Λ - removal p * i) / p.μ, i, p.γ * i / (p.μ + p.δ))

private theorem equilibrium_iff_balances (p : Rates) (f : ℝ × ℝ → ℝ) (s i r : ℝ) :
    IsEquilibrium p f (s, i, r) ↔
      p.Λ - p.μ * s - p.β * f (s, i) = 0 ∧
      p.β * f (s, i) - (p.μ + p.c + p.γ) * i + p.δ * r = 0 ∧
      p.γ * i - (p.μ + p.δ) * r = 0 := by
  simp [IsEquilibrium, field, Prod.ext_iff]

theorem isEquilibrium_iff (p : Rates) (f : ℝ × ℝ → ℝ) (x : State) : IsEquilibrium p f x ↔
    x = balanceState p x.2.1 ∧ p.β * f (x.1, x.2.1) = removal p * x.2.1 := by
  rcases x with ⟨s, i, r⟩
  rw [equilibrium_iff_balances]
  have hr : removal p * i = (p.μ + p.c + p.γ) * i - p.δ * (p.γ * i / (p.μ + p.δ)) := by
    unfold removal
    ring
  constructor
  · rintro ⟨h₁, h₂, h₃⟩
    have rEq : r = p.γ * i / (p.μ + p.δ) := (eq_div_iff (exit_pos p).ne').2 (by linarith only [h₃])
    have hi : p.β * f (s, i) = removal p * i := by rw [hr, ← rEq]; linarith only [h₂]
    have sEq : s = (p.Λ - removal p * i) / p.μ := (eq_div_iff p.death_pos.ne').2
      (by rw [← hi]; linarith only [h₁])
    exact ⟨by simp [balanceState, sEq, rEq], hi⟩
  · rintro ⟨hx, hi⟩
    change (s, i, r) = ((p.Λ - removal p * i) / p.μ, i, p.γ * i / (p.μ + p.δ)) at hx
    obtain ⟨hs, _, hrec⟩ := Prod.mk.inj hx |>.imp_right Prod.mk.inj
    change p.β * f (s, i) = removal p * i at hi
    rw [hi, hr]
    constructor
    · have h := (eq_div_iff p.death_pos.ne').1 hs
      linarith only [h, hr]
    · constructor
      · rw [hrec]; ring
      · have h := (eq_div_iff (exit_pos p).ne').1 hrec
        linarith only [h]

/-- An endemic state is an equilibrium with all compartments strictly positive (§4.1). -/
def IsEndemic (p : Rates) (f : ℝ × ℝ → ℝ) (x : State) : Prop :=
  IsEquilibrium p f x ∧ 0 < x.1 ∧ 0 < x.2.1 ∧ 0 < x.2.2

private theorem susceptible_anti (p : Rates) : StrictAnti (fun i => (balanceState p i).1) := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (sub_lt_sub_left (mul_lt_mul_of_pos_left hij (removal_pos p)) _) p.death_pos

private theorem root_unique (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f)
    {i j : ℝ} (hi : 0 < i) (hj : 0 < j) (hs : 0 ≤ (balanceState p j).1) (hij : i < j) :
    f ((balanceState p j).1, j) / j < f ((balanceState p i).1, i) / i := by
  have hsj := susceptible_anti p hij
  exact (hf.ratio_anti _ hs hi hj hij.le).trans_lt <|
    div_lt_div_of_pos_right (hf.susceptible i hi hs (hs.trans hsj.le) hsj) hi

private theorem endemic_root (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) :
    ∃ i, 0 < i ∧ 0 < (balanceState p i).1 ∧ p.β * f ((balanceState p i).1, i) = removal p * i := by
  let S := fun i => (balanceState p i).1
  let b := p.Λ / removal p
  have hb : 0 < b := div_pos p.recruitment_pos (removal_pos p)
  have hSb : S b = 0 := by simp [S, b, balanceState, (removal_pos p).ne', mul_comm (removal p)]
  have hS : Continuous S := by dsimp [S, balanceState]; fun_prop
  have hS₀ : S 0 = (diseaseFree p).1 := by simp [S, balanceState, diseaseFree]
  have hSpos : 0 < S 0 := by rw [hS₀]; exact div_pos p.recruitment_pos p.death_pos
  have hth : removal p / p.β < sSup ((fun i => f (S 0, i) / i) '' Ioi 0) := by
    rw [← derivWithin_eq_sSup hf hSpos.le, hS₀, div_lt_iff₀ p.transmission_pos]
    simpa [reproductionNumber, lt_div_iff₀ (removal_pos p), mul_comm] using hR
  obtain ⟨_, ⟨j, hj, rfl⟩, hgain⟩ := exists_lt_of_lt_csSup
    ((nonempty_Ioi : (Ioi (0 : ℝ)).Nonempty).image (fun i => f (S 0, i) / i)) hth
  have hcont := hf.smooth.continuousOn.continuousAt <|
    (isOpen_Ioi.prod isOpen_Ioi).mem_nhds (show (S 0, j) ∈ Ioi 0 ×ˢ Ioi 0 from ⟨hSpos, hj⟩)
  have hpair : ContinuousAt (fun i => (S i, j)) 0 := hS.continuousAt.prodMk continuousAt_const
  have hfj : ContinuousAt (fun i => f (S i, j)) 0 :=
    ContinuousAt.comp (g := f) (f := fun i => (S i, j)) hcont hpair
  have ht : ContinuousAt (fun i => f (S i, j) / j) 0 := hfj.div_const _
  have hev : ∀ᶠ a in 𝓝[>] (0 : ℝ), 0 < a ∧ a < j ∧ a < b ∧ removal p / p.β < f (S a, j) / j := by
    filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hj),
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hb),
      mem_nhdsWithin_of_mem_nhds (ht.tendsto.eventually (Ioi_mem_nhds hgain))] with a ha haj hab hg
    exact ⟨ha, haj, hab, hg⟩
  obtain ⟨a, ha, haj, hab, hlow⟩ := hev.exists
  have hSa : 0 ≤ S a := hSb ▸ (susceptible_anti p hab).le
  have hl : removal p / p.β < f (S a, a) / a := hlow.trans_le (hf.ratio_anti _ hSa ha hj haj.le)
  let G := fun i => p.β * f (S i, i) - removal p * i
  have hGa : 0 < G a := by
    have h := (div_lt_div_iff₀ p.transmission_pos ha).1 hl
    dsimp [G]; linarith only [h]
  have hGb : G b < 0 := by simp [G, hSb, hf.zero_left b hb.le, mul_pos (removal_pos p) hb]
  have hG : ContinuousOn G (Icc a b) := by
    apply ContinuousOn.sub _ (continuous_const.mul continuous_id).continuousOn
    apply continuousOn_const.mul
    apply hf.continuousOn.comp (hS.prodMk continuous_id).continuousOn
    intro i hi
    exact ⟨hSb ▸ (susceptible_anti p).antitone hi.2, ha.le.trans hi.1⟩
  obtain ⟨i, hi, hroot⟩ := intermediate_value_Icc' hab.le hG ⟨hGb.le, hGa.le⟩
  have hib : i < b := lt_of_le_of_ne hi.2 (fun he => hGb.ne (he ▸ hroot))
  exact ⟨i, ha.trans_le hi.1, hSb ▸ susceptible_anti p hib, sub_eq_zero.mp hroot⟩

/-- If `R₀ > 1` and `f` satisfies `IsIncidence` (in particular, continuity on the closed
nonnegative quadrant, `C¹` regularity in its interior and (H1)–(H3)), there is exactly one
strictly positive equilibrium. Its susceptible and recovered coordinates are fixed by its
infective coordinate. Normalization makes this result independent of the delay distribution
(Elazzouzi et al., §4.1, Lemma 1). -/
theorem existsUnique_endemic (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f)
    (hR : 1 < reproductionNumber p f) : ∃! x, IsEndemic p f x := by
  obtain ⟨i, hi, hs, h⟩ := endemic_root p hf hR
  have e : IsEquilibrium p f (balanceState p i) := (isEquilibrium_iff ..).2 ⟨rfl, h⟩
  refine ⟨balanceState p i, ⟨e, hs, hi, div_pos (mul_pos p.recovery_pos hi) (exit_pos p)⟩, ?_⟩
  rintro x ⟨hx, hxs, hxi, _⟩
  obtain ⟨hx', hbal⟩ := (isEquilibrium_iff ..).1 hx
  have eqratio {s j : ℝ} (hj : 0 < j) (hb : p.β * f (s, j) = removal p * j) :
      f (s, j) / j = removal p / p.β := (div_eq_div_iff hj.ne' p.transmission_pos.ne').2
    (by linarith only [hb])
  have heq : x.2.1 = i := by
    by_contra hn
    rcases lt_or_gt_of_ne hn with hlt | hgt
    · have ht := root_unique p hf hxi hi hs.le hlt
      rw [← hx', eqratio hi h, eqratio hxi hbal] at ht
      exact ht.false
    · have hsx : 0 ≤ (balanceState p x.2.1).1 := by rw [← hx']; exact hxs.le
      have ht := root_unique p hf hi hxi hsx hgt
      rw [← hx', eqratio hi h, eqratio hxi hbal] at ht
      exact ht.false
  exact hx'.trans (congrArg (balanceState p) heq)

/-- At or below threshold there is no positive equilibrium: at its positive infective coordinate
its incidence per infective would be strictly less than the disease-free linear gain. -/
theorem not_endemic_of_le_one (p : Rates) {f : ℝ × ℝ → ℝ} (hf : IsIncidence f)
    (hR : reproductionNumber p f ≤ 1) (x : State) : ¬ IsEndemic p f x := by
  rintro ⟨hx, hs, hi, _⟩
  obtain ⟨hx', hbal⟩ := (isEquilibrium_iff ..).1 hx
  have h₀ : 0 ≤ (diseaseFree p).1 := (div_pos p.recruitment_pos p.death_pos).le
  have hlt : x.1 < (diseaseFree p).1 := calc
    x.1 = (balanceState p x.2.1).1 := congrArg Prod.fst hx'
    _ < (balanceState p 0).1 := susceptible_anti p hi
    _ = _ := by simp [balanceState, diseaseFree]
  have hq := div_lt_div_of_pos_right (hf.susceptible _ hi hs.le h₀ hlt) hi
  have hsup := le_csSup (hf.ratio_bdd _ h₀)
    (mem_image_of_mem (fun i => f ((diseaseFree p).1, i) / i) hi)
  rw [← derivWithin_eq_sSup hf h₀] at hsup
  have hg := mul_lt_mul_of_pos_left (hq.trans_le hsup) p.transmission_pos
  have hr : p.β * (f (x.1, x.2.1) / x.2.1) = removal p := by
    rw [← mul_div_assoc, hbal, mul_div_cancel_right₀ _ hi.ne']
  rw [hr] at hg
  exact (not_lt_of_ge hR) ((lt_div_iff₀ (removal_pos p)).2 (by simpa using hg))

/-- The history is nonnegative throughout `[-h,0]` and all three compartments are strictly
positive at its right endpoint (§2). Continuity is required by `IsSolution`. -/
def AdmissibleHistory (K : Kernel) (x : ℝ → State) : Prop :=
  (∀ θ ∈ Icc (-K.h) 0, 0 ≤ x θ) ∧ 0 < (x 0).1 ∧ 0 < (x 0).2.1 ∧ 0 < (x 0).2.2

/-- Solutions with admissible histories whose current state has total population strictly below
`Λ/μ`: the positive interior used in the Lyapunov argument in §§4.2–4.3. -/
def InteriorSolution (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (x : ℝ → State) : Prop :=
  IsSolution p K f x ∧ AdmissibleHistory K x ∧ (x 0).1 + (x 0).2.1 + (x 0).2.2 < p.Λ / p.μ

/-- Lyapunov stability and global attraction relative to the feasible interior: sufficiently
close initial histories (uniformly on `[-h,0]`) stay close at every nonnegative time, and every
interior solution tends to the equilibrium. The product distance is the maximum component
distance, the componentwise form of the history sup norm (§2). -/
def GloballyAsymptoticallyStable (p : Rates) (K : Kernel) (f : ℝ × ℝ → ℝ) (e : State) : Prop :=
  (∀ ε > (0 : ℝ), ∃ η > (0 : ℝ), ∀ x, InteriorSolution p K f x →
    (∀ θ ∈ Icc (-K.h) 0, dist (x θ) e < η) → ∀ t ≥ 0, dist (x t) e < ε) ∧
    ∀ x, InteriorSolution p K f x → Tendsto x atTop (𝓝 e)

end Domains.Biology.Epidemiology.SIRIDistributedDelayRelapse
