/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Dynamics.FixedPoints.Topology
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Topology.Algebra.Monoid
import Mathlib.Topology.Order.Basic
import Mathlib.Topology.Order.MonotoneConvergence
import Mathlib.Topology.Separation.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Closed-form extinction probabilities for an SIV model with free virus

The two-type branching approximation of the salmon ISAv SIV model and its
explicit extinction probabilities: the disease-free level `Sbar`, the threshold
`R0`, the offspring generating function `offspringGF`, its mean matrix
`meanMatrix`, and the closed-form extinction probabilities `q1closed` and
`q2closed`. The main result `extinctionProb_closedForm` shows that, for positive
rates `β, μ, α, ω, δ`, the mean matrix is strictly positive and identifies the
limit of the iterates `F^[n] (0, 0)`: it is `(1, 1)` when `R0 ≤ 1`, and
`(q1closed, q2closed)` — a fixed point of `F` in `(0, 1)²` — when `R0 > 1`, in
which case the extinction probability from `j₁` infected hosts and `j₂` virions
is `q₁^j₁ * q₂^j₂`. The proof iterates the monotone map `F` from `(0, 0)`,
classifies fixed points in the unit square through a quadratic equation for
`1 - u₁`, and uses minimality of the limit for the supercritical case.

Sources: E. Milliken, "The Probability of Extinction of Infectious Salmon Anemia
Virus in One and Two Patches", Bulletin of Mathematical Biology 79 (2017),
2887–2904, https://doi.org/10.1007/s11538-017-0355-5 (published version of
arXiv:1611.04406); E. Milliken, "The probability of extinction of ISAv in one and
two patches", arXiv 2016, Theorem 2.1 (multitype branching extinction criterion)
and Section 3 (one-patch SIV model, generating function and closed-form extinction
probabilities), https://doi.org/10.48550/arXiv.1611.04406.
-/

@[expose] public section

namespace WantedExt.Biology.SIVFreeVirusExtinctionWanted

open Filter Topology

/-- Disease-free susceptible level `Sbar = β / μ`: the susceptible equilibrium of the
SIV system with susceptible birth rate `β` and density-dependent mortality `μ`. -/
noncomputable def Sbar (β μ : ℝ) : ℝ := β / μ

/-- Basic reproduction number `R0 = (δ + ω) * β / (α * ω * μ)` of the SIV model with
infected-host mortality `α`, viral clearance rate `ω` and shedding rate `δ`. This is the
deterministic threshold: the disease-free equilibrium is globally asymptotically stable
if and only if `R0 ≤ 1` (background context, not formalized here). -/
noncomputable def R0 (β μ α ω δ : ℝ) : ℝ := (δ + ω) * β / (α * ω * μ)

/-- Offspring generating function of the embedded two-type Galton–Watson process for
`(I, V)`, freezing `S ≡ Sbar`:
`F₁(u₁,u₂) = (α + δ u₁ u₂ + Sbar u₁²) / (α + δ + Sbar)` and
`F₂(u₁,u₂) = (ω + Sbar u₁ u₂) / (ω + Sbar)`.
An infected host dies, sheds a virion (offspring of types 1 and 2) or infects a
susceptible (two type-1 offspring) with probabilities proportional to `α, δ, Sbar`;
a virion is cleared or infects (offspring of types 1 and 2) with probabilities
proportional to `ω, Sbar`. A quotient whose denominator vanishes is taken to be `0`.
Milliken (Section 3 of arXiv:1611.04406) takes `β, μ, α, ω, δ` positive, and then every
denominator is positive. -/
noncomputable def offspringGF (β μ α ω δ : ℝ) : ℝ × ℝ → ℝ × ℝ :=
  fun u =>
    ((α + δ * u.1 * u.2 + Sbar β μ * u.1 ^ 2) / (α + δ + Sbar β μ),
      (ω + Sbar β μ * u.1 * u.2) / (ω + Sbar β μ))

/-- Mean matrix of `offspringGF` (its Jacobian at `(1, 1)`), indexed by `Fin 2`:
row 0 is `((δ + 2 Sbar) / (α + δ + Sbar), δ / (α + δ + Sbar))` and row 1 is
`(Sbar / (ω + Sbar), Sbar / (ω + Sbar))`. Under positive parameters every entry is
positive, so the matrix is primitive (already at exponent one). -/
noncomputable def meanMatrix (β μ α ω δ : ℝ) : Fin 2 → Fin 2 → ℝ :=
  fun i j =>
    if i.val = 0 then
      if j.val = 0 then (δ + 2 * Sbar β μ) / (α + δ + Sbar β μ)
      else δ / (α + δ + Sbar β μ)
    else if j.val = 0 then Sbar β μ / (ω + Sbar β μ)
    else Sbar β μ / (ω + Sbar β μ)

/-- Closed-form extinction probability starting from one infected host (supercritical
case): `q₁ = (α + δ + ω + Sbar - √D) / (2 Sbar)` with
`D = (α - (ω + Sbar))² + δ (δ + 2 (α + ω + Sbar))`. -/
noncomputable def q1closed (β μ α ω δ : ℝ) : ℝ :=
  (α + δ + ω + Sbar β μ -
    Real.sqrt ((α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)))) /
    (2 * Sbar β μ)

/-- Closed-form extinction probability starting from one virion (supercritical case):
`q₂ = ω / (ω + Sbar (1 - q₁))`, with `q₁` from `q1closed`. -/
noncomputable def q2closed (β μ α ω δ : ℝ) : ℝ :=
  ω / (ω + Sbar β μ * (1 - q1closed β μ α ω δ))

private theorem offspringGF_fst (β μ α ω δ : ℝ) (u : ℝ × ℝ) :
    (offspringGF β μ α ω δ u).1
      = (α + δ * u.1 * u.2 + Sbar β μ * u.1 ^ 2) / (α + δ + Sbar β μ) := rfl

private theorem offspringGF_snd (β μ α ω δ : ℝ) (u : ℝ × ℝ) :
    (offspringGF β μ α ω δ u).2 = (ω + Sbar β μ * u.1 * u.2) / (ω + Sbar β μ) := rfl

private theorem meanMatrix_pos (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) :
    ∀ i j, 0 < meanMatrix β μ α ω δ i j := by
  intro i j
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hd1 : 0 < α + δ + Sbar β μ := by linarith [hα, hδ, hS]
  have hd2 : 0 < ω + Sbar β μ := by linarith [hω, hS]
  simp only [meanMatrix]
  split
  · split
    · exact div_pos (by linarith [hδ, hS]) hd1
    · exact div_pos hδ hd1
  · split
    · exact div_pos hS hd2
    · exact div_pos hS hd2

private theorem offspringGF_mem (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (u : ℝ × ℝ)
    (hu1 : 0 ≤ u.1) (hu1' : u.1 ≤ 1) (hu2 : 0 ≤ u.2) (hu2' : u.2 ≤ 1) :
    0 ≤ (offspringGF β μ α ω δ u).1 ∧ (offspringGF β μ α ω δ u).1 ≤ 1 ∧
    0 ≤ (offspringGF β μ α ω δ u).2 ∧ (offspringGF β μ α ω δ u).2 ≤ 1 := by
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hd1 : 0 < α + δ + Sbar β μ := by linarith [hα, hδ, hS]
  have hd2 : 0 < ω + Sbar β μ := by linarith [hω, hS]
  have hmul : u.1 * u.2 ≤ 1 := by
    have e := mul_le_mul_of_nonneg_left hu1' hu2
    linarith [e, hu2']
  have hsq : u.1 ^ 2 ≤ 1 := pow_le_one₀ hu1 hu1'
  rw [offspringGF_fst, offspringGF_snd]
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact div_nonneg (by positivity) hd1.le
  · rw [div_le_one hd1]
    have e1 : δ * (u.1 * u.2) ≤ δ * 1 := mul_le_mul_of_nonneg_left hmul hδ.le
    have e2 : Sbar β μ * u.1 ^ 2 ≤ Sbar β μ * 1 :=
      mul_le_mul_of_nonneg_left hsq hS.le
    linarith [e1, e2]
  · exact div_nonneg (by positivity) hd2.le
  · rw [div_le_one hd2]
    have e3 : Sbar β μ * (u.1 * u.2) ≤ Sbar β μ * 1 :=
      mul_le_mul_of_nonneg_left hmul hS.le
    linarith [e3]

private theorem offspringGF_mono (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (u v : ℝ × ℝ)
    (hu1 : 0 ≤ u.1) (hu2 : 0 ≤ u.2) (hv1 : 0 ≤ v.1)
    (h1 : u.1 ≤ v.1) (h2 : u.2 ≤ v.2) :
    (offspringGF β μ α ω δ u).1 ≤ (offspringGF β μ α ω δ v).1 ∧
    (offspringGF β μ α ω δ u).2 ≤ (offspringGF β μ α ω δ v).2 := by
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hd1 : 0 < α + δ + Sbar β μ := by linarith [hα, hδ, hS]
  have hd2 : 0 < ω + Sbar β μ := by linarith [hω, hS]
  have hmul : u.1 * u.2 ≤ v.1 * v.2 := mul_le_mul h1 h2 hu2 hv1
  have hsq : u.1 ^ 2 ≤ v.1 ^ 2 := pow_le_pow_left₀ hu1 h1 2
  rw [offspringGF_fst _ _ _ _ _ u, offspringGF_fst _ _ _ _ _ v,
    offspringGF_snd _ _ _ _ _ u, offspringGF_snd _ _ _ _ _ v]
  constructor
  · rw [div_le_div_iff_of_pos_right hd1]
    have e1 : δ * (u.1 * u.2) ≤ δ * (v.1 * v.2) :=
      mul_le_mul_of_nonneg_left hmul hδ.le
    have e2 : Sbar β μ * u.1 ^ 2 ≤ Sbar β μ * v.1 ^ 2 :=
      mul_le_mul_of_nonneg_left hsq hS.le
    linarith [e1, e2]
  · rw [div_le_div_iff_of_pos_right hd2]
    have e3 : Sbar β μ * (u.1 * u.2) ≤ Sbar β μ * (v.1 * v.2) :=
      mul_le_mul_of_nonneg_left hmul hS.le
    linarith [e3]

private theorem offspringGF_cont (β μ α ω δ : ℝ) :
    Continuous (offspringGF β μ α ω δ) := by
  unfold offspringGF
  refine Continuous.prodMk ?_ ?_
  · exact (((continuous_const.add ((continuous_const.mul continuous_fst).mul
      continuous_snd)).add (continuous_const.mul (continuous_fst.pow 2)))).div_const _
  · exact ((continuous_const.add ((continuous_const.mul continuous_fst).mul
      continuous_snd))).div_const _

private theorem R0_le_one_iff (β μ α ω δ : ℝ) (hα : 0 < α) (hω : 0 < ω)
    (hμ : 0 < μ) : R0 β μ α ω δ ≤ 1 ↔ (δ + ω) * β ≤ α * ω * μ := by
  have hden : 0 < α * ω * μ := by positivity
  have hR0 : R0 β μ α ω δ = (δ + ω) * β / (α * ω * μ) := rfl
  rw [hR0]
  exact div_le_one hden

private theorem one_lt_R0_iff (β μ α ω δ : ℝ) (hα : 0 < α) (hω : 0 < ω)
    (hμ : 0 < μ) : 1 < R0 β μ α ω δ ↔ α * ω * μ < (δ + ω) * β := by
  have hden : 0 < α * ω * μ := by positivity
  have hR0 : R0 β μ α ω δ = (δ + ω) * β / (α * ω * μ) := rfl
  rw [hR0]
  exact one_lt_div hden

private theorem Sbar_mul_add (β μ δ ω : ℝ) :
    Sbar β μ * (δ + ω) = (δ + ω) * β / μ := by
  have hS : Sbar β μ = β / μ := rfl
  rw [hS]
  ring

private theorem fixedPoint_eqs (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (u : ℝ × ℝ)
    (hfix : offspringGF β μ α ω δ u = u) :
    u.2 * (ω + Sbar β μ * (1 - u.1)) = ω ∧
    (1 - u.1) * (Sbar β μ ^ 2 * (1 - u.1) ^ 2
      + Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - u.1)
      + (α * ω - Sbar β μ * (δ + ω))) = 0 := by
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hd1 : 0 < α + δ + Sbar β μ := by linarith [hα, hδ, hS]
  have hd2 : 0 < ω + Sbar β μ := by linarith [hω, hS]
  have h1 : (offspringGF β μ α ω δ u).1 = u.1 := congrArg Prod.fst hfix
  have h2 : (offspringGF β μ α ω δ u).2 = u.2 := congrArg Prod.snd hfix
  rw [offspringGF_fst] at h1
  rw [offspringGF_snd] at h2
  rw [div_eq_iff (ne_of_gt hd1)] at h1
  rw [div_eq_iff (ne_of_gt hd2)] at h2
  constructor
  · linear_combination -h2
  · linear_combination (ω + Sbar β μ * (1 - u.1)) * h1 + δ * u.1 * h2

private theorem fixedPoint_one (β μ ω : ℝ) (hω : 0 < ω) (u : ℝ × ℝ)
    (h10 : 1 - u.1 = 0) (hE2 : u.2 * (ω + Sbar β μ * (1 - u.1)) = ω) :
    u = (1, 1) := by
  have hu1e : u.1 = 1 := by linarith [h10]
  rw [h10] at hE2
  have h2e : u.2 * ω = 1 * ω := by simpa using hE2
  have hu2e : u.2 = 1 := mul_right_cancel₀ (ne_of_gt hω) h2e
  exact Prod.ext_iff.mpr ⟨hu1e, hu2e⟩

private theorem q1_bounds (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (hR0 : 1 < R0 β μ α ω δ) :
    0 < q1closed β μ α ω δ ∧ q1closed β μ α ω δ < 1 := by
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hT : 0 < α + δ + ω + Sbar β μ := by linarith [hα, hδ, hω, hS]
  have hDpos : 0 < (α - (ω + Sbar β μ)) ^ 2
      + δ * (δ + 2 * (α + ω + Sbar β μ)) := by
    have e2 : 0 < δ * (δ + 2 * (α + ω + Sbar β μ)) :=
      mul_pos hδ (by linarith [hδ, hα, hω, hS])
    linarith [sq_nonneg (α - (ω + Sbar β μ)), e2]
  have hDexpand : (α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ))
      = (α + δ + ω + Sbar β μ) ^ 2 - 4 * α * (ω + Sbar β μ) := by ring
  have hsq_lt : Real.sqrt ((α - (ω + Sbar β μ)) ^ 2
      + δ * (δ + 2 * (α + ω + Sbar β μ))) < α + δ + ω + Sbar β μ := by
    apply (Real.sqrt_lt' hT).mpr
    have h4 : 0 < 4 * α * (ω + Sbar β μ) := by positivity
    linarith [hDexpand, h4]
  have h2S : 0 < 2 * Sbar β μ := by linarith [hS]
  have hq : q1closed β μ α ω δ = (α + δ + ω + Sbar β μ - Real.sqrt
      ((α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ))))
      / (2 * Sbar β μ) := rfl
  have hR0' : α * ω * μ < (δ + ω) * β :=
    (one_lt_R0_iff β μ α ω δ hα hω hμ).mp hR0
  have hkey : α * ω < Sbar β μ * (δ + ω) := by
    have hSeq : Sbar β μ * (δ + ω) = (δ + ω) * β / μ := Sbar_mul_add β μ δ ω
    rw [hSeq, lt_div_iff₀ hμ]
    exact hR0'
  constructor
  · rw [hq]
    exact div_pos (sub_pos.mpr hsq_lt) h2S
  · rw [hq, div_lt_one h2S]
    by_cases hle : α + δ + ω + Sbar β μ - 2 * Sbar β μ ≤ 0
    · have hsqrt_pos : 0 < Real.sqrt ((α - (ω + Sbar β μ)) ^ 2
        + δ * (δ + 2 * (α + ω + Sbar β μ))) := Real.sqrt_pos.mpr hDpos
      linarith [hle, hsqrt_pos]
    · have hpos : 0 < α + δ + ω + Sbar β μ - 2 * Sbar β μ := lt_of_not_ge hle
      have hDeq : ((α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)))
          - (α + δ + ω + Sbar β μ - 2 * Sbar β μ) ^ 2
          = 4 * (Sbar β μ * (δ + ω) - α * ω) := by linear_combination hDexpand
      have hpos2 : 0 < ((α - (ω + Sbar β μ)) ^ 2
          + δ * (δ + 2 * (α + ω + Sbar β μ)))
          - (α + δ + ω + Sbar β μ - 2 * Sbar β μ) ^ 2 := by
        rw [hDeq]
        linarith [hkey]
      have hsq2 : (α + δ + ω + Sbar β μ - 2 * Sbar β μ) ^ 2
          < (α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)) := by
        linarith [hpos2]
      have hlt : α + δ + ω + Sbar β μ - 2 * Sbar β μ < Real.sqrt
          ((α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ))) :=
        (Real.lt_sqrt (le_of_lt hpos)).mpr hsq2
      linarith [hlt]

private theorem q2_bounds (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (hR0 : 1 < R0 β μ α ω δ) :
    0 < q2closed β μ α ω δ ∧ q2closed β μ α ω δ < 1 := by
  have hq1lt := (q1_bounds β μ α ω δ hβ hμ hα hω hδ hR0).2
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hD : 0 < ω + Sbar β μ * (1 - q1closed β μ α ω δ) := by
    have hnn : 0 ≤ Sbar β μ * (1 - q1closed β μ α ω δ) :=
      mul_nonneg hS.le (sub_nonneg.mpr hq1lt.le)
    linarith [hω, hnn]
  have hq : q2closed β μ α ω δ
      = ω / (ω + Sbar β μ * (1 - q1closed β μ α ω δ)) := rfl
  constructor
  · rw [hq]
    exact div_pos hω hD
  · rw [hq, div_lt_one hD]
    have hpos : 0 < Sbar β μ * (1 - q1closed β μ α ω δ) :=
      mul_pos hS (sub_pos.mpr hq1lt)
    linarith [hpos]

private theorem offspringGF_fixed (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (hR0 : 1 < R0 β μ α ω δ) :
    offspringGF β μ α ω δ (q1closed β μ α ω δ, q2closed β μ α ω δ)
      = (q1closed β μ α ω δ, q2closed β μ α ω δ) := by
  have hq1lt := (q1_bounds β μ α ω δ hβ hμ hα hω hδ hR0).2
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hd1 : 0 < α + δ + Sbar β μ := by linarith [hα, hδ, hS]
  have hd2 : 0 < ω + Sbar β μ := by linarith [hω, hS]
  have hD : 0 < ω + Sbar β μ * (1 - q1closed β μ α ω δ) := by
    have hnn : 0 ≤ Sbar β μ * (1 - q1closed β μ α ω δ) :=
      mul_nonneg hS.le (sub_nonneg.mpr hq1lt.le)
    linarith [hω, hnn]
  have hDne : ω + Sbar β μ * (1 - q1closed β μ α ω δ) ≠ 0 := ne_of_gt hD
  have hE2q : q2closed β μ α ω δ * (ω + Sbar β μ * (1 - q1closed β μ α ω δ))
      = ω := div_mul_cancel₀ _ hDne
  have hF2 : (offspringGF β μ α ω δ
      (q1closed β μ α ω δ, q2closed β μ α ω δ)).2
      = q2closed β μ α ω δ := by
    rw [offspringGF_snd]
    change (ω + Sbar β μ * q1closed β μ α ω δ * q2closed β μ α ω δ)
      / (ω + Sbar β μ) = q2closed β μ α ω δ
    rw [div_eq_iff (ne_of_gt hd2)]
    linear_combination -hE2q
  have hDpos : 0 < (α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)) := by
    have e2 : 0 < δ * (δ + 2 * (α + ω + Sbar β μ)) :=
      mul_pos hδ (by linarith [hδ, hα, hω, hS])
    linarith [sq_nonneg (α - (ω + Sbar β μ)), e2]
  have hDexpand : (α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ))
      = (α + δ + ω + Sbar β μ) ^ 2 - 4 * α * (ω + Sbar β μ) := by ring
  have h2S : 0 < 2 * Sbar β μ := by linarith [hS]
  have hq1_eq : q1closed β μ α ω δ * (2 * Sbar β μ)
      = (α + δ + ω + Sbar β μ) - Real.sqrt ((α - (ω + Sbar β μ)) ^ 2
        + δ * (δ + 2 * (α + ω + Sbar β μ))) :=
    div_mul_cancel₀ _ (ne_of_gt h2S)
  have hsqrt : Real.sqrt ((α - (ω + Sbar β μ)) ^ 2
      + δ * (δ + 2 * (α + ω + Sbar β μ)))
      = (α + δ + ω + Sbar β μ) - 2 * Sbar β μ * q1closed β μ α ω δ := by
    linarith [hq1_eq]
  have hsq : ((α + δ + ω + Sbar β μ) - 2 * Sbar β μ * q1closed β μ α ω δ) ^ 2
      = (α - (ω + Sbar β μ)) ^ 2 + δ * (δ + 2 * (α + ω + Sbar β μ)) := by
    rw [← hsqrt]
    exact Real.sq_sqrt hDpos.le
  have hE1 : Sbar β μ ^ 2 * q1closed β μ α ω δ ^ 2
      - Sbar β μ * (α + δ + ω + Sbar β μ) * q1closed β μ α ω δ
      + α * ω + α * Sbar β μ = 0 := by
    linear_combination (1 / 4 : ℝ) * hsq + (1 / 4 : ℝ) * hDexpand
  have hF1 : (offspringGF β μ α ω δ
      (q1closed β μ α ω δ, q2closed β μ α ω δ)).1
      = q1closed β μ α ω δ := by
    rw [offspringGF_fst]
    change (α + δ * q1closed β μ α ω δ * q2closed β μ α ω δ
      + Sbar β μ * q1closed β μ α ω δ ^ 2) / (α + δ + Sbar β μ)
      = q1closed β μ α ω δ
    rw [div_eq_iff (ne_of_gt hd1)]
    have hkey : Sbar β μ * (ω + Sbar β μ * (1 - q1closed β μ α ω δ))
        * (α + δ * q1closed β μ α ω δ * q2closed β μ α ω δ
          + Sbar β μ * q1closed β μ α ω δ ^ 2
          - q1closed β μ α ω δ * (α + δ + Sbar β μ)) = 0 := by
      linear_combination (Sbar β μ * (1 - q1closed β μ α ω δ)) * hE1
        + (Sbar β μ * δ * q1closed β μ α ω δ) * hE2q
    have hG0 : α + δ * q1closed β μ α ω δ * q2closed β μ α ω δ
        + Sbar β μ * q1closed β μ α ω δ ^ 2
        - q1closed β μ α ω δ * (α + δ + Sbar β μ) = 0 :=
      (mul_eq_zero.mp hkey).resolve_left (mul_ne_zero (ne_of_gt hS) hDne)
    linarith [hG0]
  exact Prod.ext_iff.mpr ⟨hF1, hF2⟩

private theorem classify_le (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (hR0 : R0 β μ α ω δ ≤ 1)
    (u : ℝ × ℝ) (hu1' : u.1 ≤ 1)
    (hfix : offspringGF β μ α ω δ u = u) : u = (1, 1) := by
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  obtain ⟨hE2, hxQ⟩ := fixedPoint_eqs β μ α ω δ hβ hμ hα hω hδ u hfix
  have hR0' : (δ + ω) * β ≤ α * ω * μ :=
    (R0_le_one_iff β μ α ω δ hα hω hμ).mp hR0
  have hle : Sbar β μ * (δ + ω) ≤ α * ω := by
    have hSeq : Sbar β μ * (δ + ω) = (δ + ω) * β / μ := Sbar_mul_add β μ δ ω
    rw [hSeq, div_le_iff₀ hμ]
    exact hR0'
  have hC : 0 ≤ α * ω - Sbar β μ * (δ + ω) := by linarith [hle]
  have hsum : 0 < δ + ω := by linarith [hδ, hω]
  have hslt : Sbar β μ < α := by
    have h2 : α * ω < α * (δ + ω) := by
      have hpos : 0 < α * δ := mul_pos hα hδ
      linarith [hpos]
    have e1 : Sbar β μ * (δ + ω) < α * (δ + ω) := lt_of_le_of_lt hle h2
    exact lt_of_mul_lt_mul_right e1 hsum.le
  have hL : 0 < Sbar β μ * (α + δ + ω - Sbar β μ) :=
    mul_pos hS (sub_pos.mpr (lt_of_lt_of_le hslt (by linarith [hδ, hω])))
  cases mul_eq_zero.mp hxQ with
  | inl h10 => exact fixedPoint_one β μ ω hω u h10 hE2
  | inr hQ =>
    have hnn2 : 0 ≤ Sbar β μ ^ 2 * (1 - u.1) ^ 2 := by positivity
    have hLa : Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - u.1) = 0 := by
      have hnn : 0 ≤ Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - u.1) :=
        mul_nonneg hL.le (sub_nonneg.mpr hu1')
      linarith [hQ, hC, hnn2, hnn]
    have hx0 : 1 - u.1 = 0 := (mul_eq_zero.mp hLa).resolve_left (ne_of_gt hL)
    exact fixedPoint_one β μ ω hω u hx0 hE2

private theorem classify_gt (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (hR0 : 1 < R0 β μ α ω δ)
    (u : ℝ × ℝ) (hu1' : u.1 ≤ 1)
    (hfix : offspringGF β μ α ω δ u = u) :
    u = (1, 1) ∨ u = (q1closed β μ α ω δ, q2closed β μ α ω δ) := by
  have hq1lt := (q1_bounds β μ α ω δ hβ hμ hα hω hδ hR0).2
  have hS : 0 < Sbar β μ := div_pos hβ hμ
  have hFq := offspringGF_fixed β μ α ω δ hβ hμ hα hω hδ hR0
  obtain ⟨hE2q, hxQq⟩ := fixedPoint_eqs β μ α ω δ hβ hμ hα hω hδ
    (q1closed β μ α ω δ, q2closed β μ α ω δ) hFq
  have h1q1ne : 1 - (q1closed β μ α ω δ, q2closed β μ α ω δ).1 ≠ 0 :=
    sub_ne_zero.mpr (ne_of_gt hq1lt)
  have hQa1 : Sbar β μ ^ 2 * (1 - q1closed β μ α ω δ) ^ 2
      + Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - q1closed β μ α ω δ)
      + (α * ω - Sbar β μ * (δ + ω)) = 0 :=
    (mul_eq_zero.mp hxQq).resolve_left h1q1ne
  have hE2qc : q2closed β μ α ω δ * (ω + Sbar β μ * (1 - q1closed β μ α ω δ))
      = ω := hE2q
  obtain ⟨hE2, hxQ⟩ := fixedPoint_eqs β μ α ω δ hβ hμ hα hω hδ u hfix
  have hR0' : α * ω * μ < (δ + ω) * β :=
    (one_lt_R0_iff β μ α ω δ hα hω hμ).mp hR0
  have hCneg : α * ω - Sbar β μ * (δ + ω) < 0 := by
    have hSeq : Sbar β μ * (δ + ω) = (δ + ω) * β / μ := Sbar_mul_add β μ δ ω
    have hgt : α * ω < Sbar β μ * (δ + ω) := by
      rw [hSeq, lt_div_iff₀ hμ]
      exact hR0'
    linarith [hgt]
  have hD : 0 < ω + Sbar β μ * (1 - q1closed β μ α ω δ) := by
    have hnn : 0 ≤ Sbar β μ * (1 - q1closed β μ α ω δ) :=
      mul_nonneg hS.le (sub_nonneg.mpr hq1lt.le)
    linarith [hω, hnn]
  cases mul_eq_zero.mp hxQ with
  | inl h10 =>
    exact Or.inl (fixedPoint_one β μ ω hω u h10 hE2)
  | inr hQ =>
    have hfactor : (Sbar β μ ^ 2 * (1 - u.1) ^ 2
          + Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - u.1)
          + (α * ω - Sbar β μ * (δ + ω)))
          - (Sbar β μ ^ 2 * (1 - q1closed β μ α ω δ) ^ 2
          + Sbar β μ * (α + δ + ω - Sbar β μ) * (1 - q1closed β μ α ω δ)
          + (α * ω - Sbar β μ * (δ + ω)))
        = ((1 - u.1) - (1 - q1closed β μ α ω δ))
          * (Sbar β μ ^ 2 * ((1 - u.1) + (1 - q1closed β μ α ω δ))
            + Sbar β μ * (α + δ + ω - Sbar β μ)) := by ring
    rw [hQ, hQa1] at hfactor
    have hfactor0 : ((1 - u.1) - (1 - q1closed β μ α ω δ))
        * (Sbar β μ ^ 2 * ((1 - u.1) + (1 - q1closed β μ α ω δ))
          + Sbar β μ * (α + δ + ω - Sbar β μ)) = 0 := by
      simpa using hfactor.symm
    cases mul_eq_zero.mp hfactor0 with
    | inl hdiff =>
      have hu1e : u.1 = q1closed β μ α ω δ := by linarith [hdiff]
      rw [hu1e] at hE2
      have hcancel : u.2 * (ω + Sbar β μ * (1 - q1closed β μ α ω δ))
          = q2closed β μ α ω δ * (ω + Sbar β μ * (1 - q1closed β μ α ω δ)) := by
        rw [hE2, hE2qc]
      have hu2e : u.2 = q2closed β μ α ω δ :=
        mul_right_cancel₀ (ne_of_gt hD) hcancel
      exact Or.inr (Prod.ext_iff.mpr ⟨hu1e, hu2e⟩)
    | inr h2f =>
      have hprod : Sbar β μ ^ 2 * (1 - u.1) * (1 - q1closed β μ α ω δ)
          = α * ω - Sbar β μ * (δ + ω) := by
        linear_combination (1 - q1closed β μ α ω δ) * h2f - hQa1
      have hnn : 0 ≤ Sbar β μ ^ 2 * (1 - u.1) * (1 - q1closed β μ α ω δ) :=
        mul_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hu1'))
          (sub_nonneg.mpr hq1lt.le)
      have hFalse : False := by linarith [hprod, hnn, hCneg]
      exact hFalse.elim

private theorem iterate_succ_eq (β μ α ω δ : ℝ) (n : ℕ) :
    (offspringGF β μ α ω δ)^[n + 1] (0, 0)
      = offspringGF β μ α ω δ ((offspringGF β μ α ω δ)^[n] (0, 0)) :=
  Function.iterate_succ_apply' _ n _

private theorem iterate_mem (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) (n : ℕ) :
    0 ≤ ((offspringGF β μ α ω δ)^[n] (0, 0)).1
    ∧ ((offspringGF β μ α ω δ)^[n] (0, 0)).1 ≤ 1
    ∧ 0 ≤ ((offspringGF β μ α ω δ)^[n] (0, 0)).2
    ∧ ((offspringGF β μ α ω δ)^[n] (0, 0)).2 ≤ 1 := by
  induction n with
  | zero => exact ⟨le_rfl, zero_le_one, le_rfl, zero_le_one⟩
  | succ n ih =>
    obtain ⟨a1, a1', a2, a2'⟩ := ih
    rw [iterate_succ_eq]
    exact offspringGF_mem β μ α ω δ hβ hμ hα hω hδ
      ((offspringGF β μ α ω δ)^[n] (0, 0)) a1 a1' a2 a2'

private theorem iterate_limit (β μ α ω δ : ℝ) (hβ : 0 < β) (hμ : 0 < μ)
    (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) :
    ∃ L : ℝ × ℝ, Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0))
      atTop (𝓝 L) ∧ 0 ≤ L.1 ∧ L.1 ≤ 1 ∧ 0 ≤ L.2 ∧ L.2 ≤ 1
      ∧ offspringGF β μ α ω δ L = L := by
  have hcont := offspringGF_cont β μ α ω δ
  have hmono : ∀ n : ℕ, ((offspringGF β μ α ω δ)^[n] (0, 0)).1
      ≤ ((offspringGF β μ α ω δ)^[n + 1] (0, 0)).1
      ∧ ((offspringGF β μ α ω δ)^[n] (0, 0)).2
      ≤ ((offspringGF β μ α ω δ)^[n + 1] (0, 0)).2 := by
    intro n
    induction n with
    | zero =>
      have hmem := offspringGF_mem β μ α ω δ hβ hμ hα hω hδ (0, 0)
        le_rfl zero_le_one le_rfl zero_le_one
      exact ⟨hmem.1, hmem.2.2.1⟩
    | succ n ih =>
      obtain ⟨i1, i2⟩ := ih
      have hle := offspringGF_mono β μ α ω δ hβ hμ hα hω hδ
        ((offspringGF β μ α ω δ)^[n] (0, 0))
        ((offspringGF β μ α ω δ)^[n + 1] (0, 0))
        (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).1
        (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.2.1
        (iterate_mem β μ α ω δ hβ hμ hα hω hδ (n + 1)).1 i1 i2
      rw [iterate_succ_eq, iterate_succ_eq]
      exact hle
  have s1mono : Monotone
      (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1) :=
    monotone_nat_of_le_succ (fun n => (hmono n).1)
  have s2mono : Monotone
      (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).2) :=
    monotone_nat_of_le_succ (fun n => (hmono n).2)
  have hbdd1 : BddAbove (Set.range
      (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1)) := by
    refine ⟨1, ?_⟩
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.1
  have hbdd2 : BddAbove (Set.range
      (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).2)) := by
    refine ⟨1, ?_⟩
    intro x hx
    obtain ⟨n, rfl⟩ := hx
    exact (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.2.2
  have h1 : Tendsto (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1)
      atTop (𝓝 (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1)) :=
    tendsto_atTop_ciSup s1mono hbdd1
  have h2 : Tendsto (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).2)
      atTop (𝓝 (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2)) :=
    tendsto_atTop_ciSup s2mono hbdd2
  have hlim : Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0)) atTop
      (𝓝 ((⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1),
        (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2))) :=
    h1.prodMk_nhds h2
  have hL1le : (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1) ≤ 1 :=
    le_of_tendsto h1 (Eventually.of_forall
      (fun n => (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.1))
  have hL10 : 0 ≤ (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1) :=
    ge_of_tendsto h1 (Eventually.of_forall
      (fun n => (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).1))
  have hL2le : (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2) ≤ 1 :=
    le_of_tendsto h2 (Eventually.of_forall
      (fun n => (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.2.2))
  have hL20 : 0 ≤ (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2) :=
    ge_of_tendsto h2 (Eventually.of_forall
      (fun n => (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.2.1))
  have hLfix : offspringGF β μ α ω δ
      ((⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1),
        (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2))
      = ((⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).1),
        (⨆ n, ((offspringGF β μ α ω δ)^[n] (0, 0)).2)) :=
    isFixedPt_of_tendsto_iterate hlim hcont.continuousAt
  exact ⟨_, hlim, hL10, hL1le, hL20, hL2le, hLfix⟩

/-- **Closed-form outbreak extinction probability for the SIV model with free virus.**
For positive rates `β, μ, α, ω, δ`, the mean matrix of the two-type branching
approximation is strictly positive (hence primitive). The extinction probabilities
`(q₁, q₂)` — the limits of the extinction-by-generation-`n` probabilities
`F^[n](0, 0)` — satisfy: if `R0 ≤ 1` then `(q₁, q₂) = (1, 1)` (almost sure extinction);
if `R0 > 1` then `(q₁, q₂)` is a fixed point of `F` in `(0, 1)²`, given by
`q1closed` and `q2closed`, and the extinction probability from `j₁` infected hosts
and `j₂` virions is `q₁^j₁ * q₂^j₂`.

The deterministic claim that the disease-free equilibrium `(Sbar, 0, 0)` is globally
asymptotically stable if and only if `R0 ≤ 1` is background context and is not
formalized here.

Sources: E. Milliken, "The Probability of Extinction of Infectious Salmon Anemia
Virus in One and Two Patches", Bulletin of Mathematical Biology 79 (2017),
2887–2904, https://doi.org/10.1007/s11538-017-0355-5 (published version of
arXiv:1611.04406); E. Milliken, "The probability of extinction of ISAv in one and
two patches", arXiv 2016, Theorem 2.1 (multitype branching extinction criterion)
and Section 3 (one-patch SIV model, generating function and closed-form extinction
probabilities), https://doi.org/10.48550/arXiv.1611.04406. -/
public theorem extinctionProb_closedForm (β μ α ω δ : ℝ)
    (hβ : 0 < β) (hμ : 0 < μ) (hα : 0 < α) (hω : 0 < ω) (hδ : 0 < δ) :
    (∀ i j, 0 < meanMatrix β μ α ω δ i j) ∧
    (R0 β μ α ω δ ≤ 1 →
      Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0)) atTop (𝓝 (1, 1))) ∧
    (1 < R0 β μ α ω δ →
      Tendsto (fun n : ℕ => (offspringGF β μ α ω δ)^[n] (0, 0)) atTop
        (𝓝 (q1closed β μ α ω δ, q2closed β μ α ω δ)) ∧
      offspringGF β μ α ω δ (q1closed β μ α ω δ, q2closed β μ α ω δ) =
        (q1closed β μ α ω δ, q2closed β μ α ω δ) ∧
      0 < q1closed β μ α ω δ ∧ q1closed β μ α ω δ < 1 ∧
      0 < q2closed β μ α ω δ ∧ q2closed β μ α ω δ < 1 ∧
      ∀ j₁ j₂ : ℕ, Tendsto
        (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1 ^ j₁ *
          ((offspringGF β μ α ω δ)^[n] (0, 0)).2 ^ j₂)
        atTop (𝓝 ((q1closed β μ α ω δ) ^ j₁ * (q2closed β μ α ω δ) ^ j₂))) := by
  refine ⟨meanMatrix_pos β μ α ω δ hβ hμ hα hω hδ, ?_, ?_⟩
  · intro hR0
    obtain ⟨L, hlim, _, hL1le, _, _, hLfix⟩ :=
      iterate_limit β μ α ω δ hβ hμ hα hω hδ
    have hL : L = (1, 1) :=
      classify_le β μ α ω δ hβ hμ hα hω hδ hR0 L hL1le hLfix
    rw [hL] at hlim
    exact hlim
  · intro hR0
    obtain ⟨L, hlim, _, hL1le, _, _, hLfix⟩ :=
      iterate_limit β μ α ω δ hβ hμ hα hω hδ
    obtain ⟨hq1pos, hq1lt⟩ := q1_bounds β μ α ω δ hβ hμ hα hω hδ hR0
    obtain ⟨hq2pos, hq2lt⟩ := q2_bounds β μ α ω δ hβ hμ hα hω hδ hR0
    have hFq := offspringGF_fixed β μ α ω δ hβ hμ hα hω hδ hR0
    have hmin : ∀ n : ℕ, ((offspringGF β μ α ω δ)^[n] (0, 0)).1
        ≤ q1closed β μ α ω δ ∧ ((offspringGF β μ α ω δ)^[n] (0, 0)).2
        ≤ q2closed β μ α ω δ := by
      intro n
      induction n with
      | zero => exact ⟨hq1pos.le, hq2pos.le⟩
      | succ n ih =>
        obtain ⟨i1, i2⟩ := ih
        have hle := offspringGF_mono β μ α ω δ hβ hμ hα hω hδ
          ((offspringGF β μ α ω δ)^[n] (0, 0))
          (q1closed β μ α ω δ, q2closed β μ α ω δ)
          (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).1
          (iterate_mem β μ α ω δ hβ hμ hα hω hδ n).2.2.1
          hq1pos.le i1 i2
        rw [hFq] at hle
        rw [iterate_succ_eq]
        exact hle
    have h1c : Tendsto (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1)
        atTop (𝓝 L.1) := (continuous_fst.tendsto _).comp hlim
    have hL1q1 : L.1 ≤ q1closed β μ α ω δ :=
      le_of_tendsto h1c (Eventually.of_forall (fun n => (hmin n).1))
    have hLq : L = (q1closed β μ α ω δ, q2closed β μ α ω δ) := by
      obtain (h11 | hqq) := classify_gt β μ α ω δ hβ hμ hα hω hδ hR0 L
        hL1le hLfix
      · have h11' : L.1 = 1 := congrArg Prod.fst h11
        exact absurd h11' (ne_of_lt (lt_of_le_of_lt hL1q1 hq1lt))
      · exact hqq
    rw [hLq] at hlim
    refine ⟨hlim, hFq, hq1pos, hq1lt, hq2pos, hq2lt, ?_⟩
    intro j₁ j₂
    have hc1 : Tendsto (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).1)
        atTop (𝓝 (q1closed β μ α ω δ)) := (continuous_fst.tendsto _).comp hlim
    have hc2 : Tendsto (fun n : ℕ => ((offspringGF β μ α ω δ)^[n] (0, 0)).2)
        atTop (𝓝 (q2closed β μ α ω δ)) := (continuous_snd.tendsto _).comp hlim
    exact (hc1.pow j₁).mul (hc2.pow j₂)

end WantedExt.Biology.SIVFreeVirusExtinctionWanted
