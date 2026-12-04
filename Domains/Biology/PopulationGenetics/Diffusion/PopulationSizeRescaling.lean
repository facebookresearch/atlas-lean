/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Diffusion.PoissonRandomField
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Convex.Slope
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
# Invariance of scaled parameters under population-size rescaling

Forward-in-time simulations of a diploid Wright–Fisher population of `N` individuals (`2N`
gene copies), with mutation rate `μ` per gene copy and per generation, genic selection
coefficient `s` and recombination fraction `r` between two loci, are often sped up by a
rescaling factor `Q > 1`.
The rescaled model has `N' = N / Q` individuals and rates `μ' = Q μ`, `s' = Q s` and `r' = Q r`,
and every epoch length and the run time are divided by `Q`, so that `t' = t / Q` generations of
the rescaled run stand for `t` generations of the original one (Dabi and Schrider 2025,
Introduction). Diffusion time is measured in units of `2N` generations, `τ = t / (2N)`, as in
`WrightFisher`, and the scaled mutation, selection and recombination parameters are `θ = 4Nμ`
(as in `PoissonRandomField`), `σ = 2Ns` (as in `WrightFisher`) and `ρ = 4Nr`.

`wrightFisher_populationSizeRescaling` states what rescaling preserves and what it changes:

1. `θ`, `σ`, `ρ` and `τ` are unchanged, hence so is every quantity expressed in them and in
   allele frequencies: for instance Kimura's fixation probability `kimuraFixation σ p` at a
   fixed frequency `p`, the Sawyer–Hartl frequency spectrum `prfDensity θ σ` and the backward
   generator `generator σ` of the Wright–Fisher diffusion with genic selection.
2. A time measured in generations, `2N` times its value in units of `2N` generations, is
   divided by `Q`, so event times of the rescaled run are multiplied by `Q` to recover the
   original time scale.
3. The frequency `p = 1 / (2N)` of a single new copy becomes `p' = Q p`. For `s ≠ 0` the
   fixation probability of a new mutant becomes `(1 - e^{-2Qs}) / (1 - e^{-4Ns})` instead of
   `(1 - e^{-2s}) / (1 - e^{-4Ns})`, so the substitution rate per original generation is
   multiplied by `(1 - e^{-2Qs}) / (Q (1 - e^{-2s}))`, a factor that, as a function of `s` for
   fixed `Q`, tends to `1` exactly when `Q s` tends to `0`.

The parameters are real numbers. The statements compare the scaled parameters and quantities
expressed in them, not the finite Wright–Fisher chains, and they need neither `N` nor `N / Q`
to be an integer, nor the rescaled rates to be admissible per-generation rates (`Q r ≤ 1 / 2`,
for instance).

## Main results

* `wrightFisher_populationSizeRescaling`: items 1–3.

## References

* A. Dabi and D. R. Schrider, *Population size rescaling significantly biases outcomes of
  forward-in-time population genetic simulations*, Genetics 229 (2025), iyae180.
* M. Kimura, *On the probability of fixation of mutant genes in a population*,
  Genetics 47 (1962) 713–719.
* S. A. Sawyer and D. L. Hartl, *Population genetics of polymorphism and divergence*,
  Genetics 132 (1992) 1161–1176.
-/

@[expose] public section

open Real Set Filter
open scoped Topology

namespace Domains.Biology.PopulationGenetics.Diffusion

open MathlibExt.Biology.PopulationGenetics.Diffusion

-- **The rescaling factor tends to `1` exactly when `Q a → 0`.** For `Q > 1` and every filter `l`
-- on which `a ≠ 0` eventually, `(1 - e^{-2Qa}) / (Q (1 - e^{-2a}))` tends to `1` along `l` if and
-- only if `Q a` tends to `0` along `l`. For `a ≠ 0` the factor is `S(e^{-2a}) / Q`, where
-- `S = slope (· ^ Q) 1` is the secant slope at `1` of the strictly convex `y ↦ y ^ Q`: `S` is
-- strictly increasing on `[0, ∞)` away from `1`, below `Q` on `(0, 1)` and above `Q` on
-- `(1, ∞)` (Bernoulli's inequality), and tends to the derivative `Q` at `1`.
private theorem tendsto_rescalingFactor_iff {Q : ℝ} (hQ : 1 < Q) {l : Filter ℝ}
    (hl : ∀ᶠ a in l, a ≠ 0) :
    Tendsto (fun a => (1 - exp (-(2 * Q * a))) / (Q * (1 - exp (-(2 * a))))) l (𝓝 1) ↔
      Tendsto (fun a => Q * a) l (𝓝 0) := by
  set S : ℝ → ℝ := slope (fun y : ℝ => y ^ Q) 1 with hS
  have hQ0 : Q ≠ 0 := by linarith
  have hQpos : 0 < Q := by linarith
  have hexp_ne_one : ∀ {a : ℝ}, a ≠ 0 → exp (-(2 * a)) ≠ 1 := fun {a} ha h =>
    ha (by have := exp_eq_one_iff _ |>.1 h; linarith)
  have hfactor : ∀ {a : ℝ}, a ≠ 0 →
      (1 - exp (-(2 * Q * a))) / (Q * (1 - exp (-(2 * a)))) = S (exp (-(2 * a))) / Q := by
    intro a ha
    have h1 : exp (-(2 * a)) - 1 ≠ 0 := sub_ne_zero.2 (hexp_ne_one ha)
    have h2 : 1 - exp (-(2 * a)) ≠ 0 := fun h => h1 (by linarith)
    have hpow : exp (-(2 * a)) ^ Q = exp (-(2 * Q * a)) := by
      rw [← exp_mul]
      ring_nf
    rw [hS, slope_def_field, hpow, one_rpow]
    field_simp
    ring
  -- `S` is below `Q` on `(0, 1)` and above `Q` on `(1, ∞)`
  have hlt : ∀ {y : ℝ}, 0 < y → y < 1 → S y < Q := by
    intro y hy0 hy1
    have h := one_add_mul_self_lt_rpow_one_add (s := y - 1) (by linarith) (by linarith) hQ
    rw [add_sub_cancel] at h
    rw [hS, slope_def_field, one_rpow, div_lt_iff_of_neg (by linarith)]
    linarith
  have hgt : ∀ {y : ℝ}, 1 < y → Q < S y := by
    intro y hy1
    have h := one_add_mul_self_lt_rpow_one_add (s := y - 1) (by linarith) (by linarith) hQ
    rw [add_sub_cancel] at h
    rw [hS, slope_def_field, one_rpow, lt_div_iff₀ (by linarith)]
    linarith
  -- `S` is monotone on `[0, ∞)` away from `1`
  have hmono : ∀ {y z : ℝ}, 0 ≤ y → y ≠ 1 → z ≠ 1 → y ≤ z → S y ≤ S z := by
    intro y z hy hy1 hz1 hyz
    rcases hyz.eq_or_lt with rfl | hlt'
    · exact le_rfl
    have h := (strictConvexOn_rpow hQ).secant_strict_mono (a := 1) (x := y) (y := z)
      (by simp) hy (by simp only [mem_Ici]; linarith) hy1 hz1 hlt'
    simp only [hS, slope_def_field]
    exact h.le
  have heq : (fun a => S (exp (-(2 * a))) / Q) =ᶠ[l]
      fun a => (1 - exp (-(2 * Q * a))) / (Q * (1 - exp (-(2 * a)))) :=
    hl.mono fun a ha => (hfactor ha).symm
  have hid : Tendsto (fun a => Q * a) l (𝓝 0) ↔ Tendsto (fun a : ℝ => a) l (𝓝 0) := by
    refine ⟨fun h => ?_, fun h => by simpa using h.const_mul Q⟩
    have h' := h.const_mul Q⁻¹
    rw [mul_zero] at h'
    exact h'.congr fun a => by field_simp
  rw [hid]
  constructor
  · intro h
    rw [Metric.tendsto_nhds]
    intro ε hε
    -- the factor at `ε` lies below `1` and the factor at `-ε` above `1`
    have hlo : S (exp (-(2 * ε))) / Q < 1 := by
      rw [div_lt_one hQpos]
      exact hlt (exp_pos _) (exp_lt_one_iff.2 (by linarith))
    have hhi : 1 < S (exp (-(2 * -ε))) / Q := by
      rw [one_lt_div hQpos]
      exact hgt (one_lt_exp_iff.2 (by linarith))
    have hmem : ∀ᶠ a in l, S (exp (-(2 * a))) / Q ∈
        Ioo (S (exp (-(2 * ε))) / Q) (S (exp (-(2 * -ε))) / Q) :=
      (h.congr' heq.symm).eventually (Ioo_mem_nhds hlo hhi)
    filter_upwards [hmem, hl] with a ha ha0
    rw [Real.dist_eq, sub_zero, abs_lt]
    constructor
    · -- if `a ≤ -ε` then `e^{-2a} ≥ e^{2ε} > 1` and the factor is at least its value at `-ε`
      by_contra hge
      have hle : exp (-(2 * -ε)) ≤ exp (-(2 * a)) := exp_le_exp.2 (by linarith [not_lt.1 hge])
      have := div_le_div_of_nonneg_right (hmono (exp_pos _).le
        (one_lt_exp_iff.2 (by linarith)).ne' (hexp_ne_one ha0) hle) hQpos.le
      exact absurd ha.2 (not_lt.2 this)
    · -- if `a ≥ ε` then `e^{-2a} ≤ e^{-2ε} < 1` and the factor is at most its value at `ε`
      by_contra hge
      have hle : exp (-(2 * a)) ≤ exp (-(2 * ε)) := exp_le_exp.2 (by linarith [not_lt.1 hge])
      have := div_le_div_of_nonneg_right (hmono (exp_pos _).le (hexp_ne_one ha0)
        (exp_lt_one_iff.2 (by linarith)).ne hle) hQpos.le
      exact absurd ha.1 (not_lt.2 this)
  · intro h
    -- `S` tends to the derivative `Q` of `y ↦ y ^ Q` at `1`, and `e^{-2a} → 1` with `e^{-2a} ≠ 1`
    have hS1 : Tendsto S (𝓝[≠] 1) (𝓝 Q) := by
      have hd := hasDerivAt_rpow_const (x := 1) (p := Q) (Or.inl one_ne_zero)
      rw [one_rpow, mul_one] at hd
      exact hasDerivAt_iff_tendsto_slope.mp hd
    have hexp : Tendsto (fun a => exp (-(2 * a))) l (𝓝[≠] 1) := by
      refine tendsto_nhdsWithin_iff.2 ⟨?_, hl.mono fun a ha => hexp_ne_one ha⟩
      have hc : Continuous fun a : ℝ => exp (-(2 * a)) := by fun_prop
      have h0 := (hc.tendsto 0).comp h
      rw [mul_zero, neg_zero, exp_zero] at h0
      exact h0
    have h2 := (hS1.comp hexp).div_const Q
    rw [div_self hQ0] at h2
    exact h2.congr' heq

/-- **Invariance of scaled parameters under population-size rescaling.** Let `N > 0` be the
number of individuals of a diploid Wright–Fisher population (`2N` gene copies), `μ` its mutation
rate per gene copy and per generation, `s` its genic selection coefficient, `r` its recombination
fraction, and `Q > 1` a rescaling factor. As in Dabi and Schrider (2025, Introduction), the
rescaled model has `N' = N / Q`, `μ' = Q μ`, `s' = Q s` and `r' = Q r`, and `t' = t / Q` of its
generations stand for `t` generations of the original model. Write `θ = 4Nμ`, `σ = 2Ns`,
`ρ = 4Nr` and `τ = t / (2N)`, and `u_σ = kimuraFixation σ` for Kimura's (1962) fixation
probability. Then:

1. `θ' = θ`, `σ' = σ`, `ρ' = ρ` and `τ' = t' / (2N') = τ`. Hence every quantity
   `F(θ, σ, ρ, τ, x)` expressed in them and in an allele frequency `x` takes the same value for
   both models. For instance `u_{σ'}(p) = u_σ(p)` at every frequency `p`, and for `s ≠ 0` this
   value is `(1 - e^{-4Nsp}) / (1 - e^{-4Ns})`; the Sawyer–Hartl frequency spectrum satisfies
   `prfDensity θ' σ' x = prfDensity θ σ x`; and `generator σ' = generator σ`.
2. A time `T` in units of `2N` generations is `2N T` generations of the original model and
   `2N' T = 2N T / Q` generations of the rescaled one, and `Q (2N' T) = 2N T`. In particular the
   neutral expected pairwise coalescence time, `2N` generations (Dabi and Schrider 2025,
   Introduction), becomes `2N' = 2N / Q` generations.
3. The frequency of a single new copy, `p = 1 / (2N)`, becomes `p' = 1 / (2N') = Q p`, and
   `p' ≠ p`. For `s ≠ 0`, `u_{σ'}(p') = (1 - e^{-2Qs}) / (1 - e^{-4Ns})` while
   `u_σ(p) = (1 - e^{-2s}) / (1 - e^{-4Ns})`, and the substitution rate per original generation
   of the rescaled run, `Q⁻¹ · 2N'μ' · u_{σ'}(p')` (new mutations per generation times the
   fixation probability of each, with one rescaled generation standing for `Q` original ones),
   is the original rate `2Nμ · u_σ(p)` times `(1 - e^{-2Qs}) / (Q (1 - e^{-2s}))`. As a function of
   the selection coefficient `a`, this factor `(1 - e^{-2Qa}) / (Q (1 - e^{-2a}))` tends to `1`
   along a filter on which `a ≠ 0` eventually if and only if `Q a` tends to `0` along it. -/
theorem wrightFisher_populationSizeRescaling {N μ s r Q N' μ' s' r' : ℝ} (hN : 0 < N) (hQ : 1 < Q)
    (hN' : N' = N / Q) (hμ' : μ' = Q * μ) (hs' : s' = Q * s) (hr' : r' = Q * r) :
    -- 1. the scaled parameters and diffusion time, and what is expressed in them
    ((4 * N' * μ' = 4 * N * μ ∧ 2 * N' * s' = 2 * N * s ∧ 4 * N' * r' = 4 * N * r ∧
        ∀ t : ℝ, t / Q / (2 * N') = t / (2 * N)) ∧
      (∀ (F : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ) (t x : ℝ),
        F (4 * N' * μ') (2 * N' * s') (4 * N' * r') (t / Q / (2 * N')) x =
          F (4 * N * μ) (2 * N * s) (4 * N * r) (t / (2 * N)) x) ∧
      (∀ p : ℝ, kimuraFixation (2 * N' * s') p = kimuraFixation (2 * N * s) p) ∧
      (s ≠ 0 → ∀ p : ℝ, kimuraFixation (2 * N' * s') p =
        (1 - exp (-(4 * N * s * p))) / (1 - exp (-(4 * N * s)))) ∧
      (∀ x : ℝ, prfDensity (4 * N' * μ') (2 * N' * s') x = prfDensity (4 * N * μ) (2 * N * s) x) ∧
      generator (2 * N' * s') = generator (2 * N * s)) ∧
    -- 2. times measured in generations
    (2 * N' = 2 * N / Q ∧ ∀ T : ℝ, 2 * N' * T = 2 * N * T / Q ∧ Q * (2 * N' * T) = 2 * N * T) ∧
    -- 3. a single new mutant and the substitution rate
    (1 / (2 * N') = Q * (1 / (2 * N)) ∧ 1 / (2 * N') ≠ 1 / (2 * N) ∧
      (s ≠ 0 →
        kimuraFixation (2 * N' * s') (1 / (2 * N')) =
            (1 - exp (-(2 * Q * s))) / (1 - exp (-(4 * N * s))) ∧
          kimuraFixation (2 * N * s) (1 / (2 * N)) =
            (1 - exp (-(2 * s))) / (1 - exp (-(4 * N * s))) ∧
          Q⁻¹ * (2 * N' * μ' * kimuraFixation (2 * N' * s') (1 / (2 * N'))) =
            2 * N * μ * kimuraFixation (2 * N * s) (1 / (2 * N)) *
              ((1 - exp (-(2 * Q * s))) / (Q * (1 - exp (-(2 * s)))))) ∧
      ∀ l : Filter ℝ, (∀ᶠ a in l, a ≠ 0) →
        (Tendsto (fun a => (1 - exp (-(2 * Q * a))) / (Q * (1 - exp (-(2 * a))))) l (𝓝 1) ↔
          Tendsto (fun a => Q * a) l (𝓝 0))) := by
  subst hN' hμ' hs' hr'
  have hN0 : N ≠ 0 := hN.ne'
  have hQ0 : Q ≠ 0 := by linarith
  have hθ : 4 * (N / Q) * (Q * μ) = 4 * N * μ := by field_simp
  have hσ : 2 * (N / Q) * (Q * s) = 2 * N * s := by field_simp
  have hρ : 4 * (N / Q) * (Q * r) = 4 * N * r := by field_simp
  have hτ : ∀ t : ℝ, t / Q / (2 * (N / Q)) = t / (2 * N) := fun t => by field_simp
  have hp' : 1 / (2 * (N / Q)) = Q * (1 / (2 * N)) := by field_simp
  refine ⟨⟨⟨hθ, hσ, hρ, hτ⟩, fun F t x => by rw [hθ, hσ, hρ, hτ], fun p => by rw [hσ],
    fun hs p => by rw [hσ, kimuraFixation_two_mul_mul N s p (mul_ne_zero hN0 hs)],
    fun x => by rw [hθ, hσ], by rw [hσ]⟩,
    ⟨by field_simp, fun T => ⟨by field_simp, by field_simp⟩⟩,
    ⟨hp', ?_, fun hs => ?_, fun l hl => tendsto_rescalingFactor_iff hQ hl⟩⟩
  · rw [hp']
    have hp0 : (0 : ℝ) < 1 / (2 * N) := by positivity
    intro h
    nlinarith
  · have hNs : N * s ≠ 0 := mul_ne_zero hN0 hs
    have hu' : kimuraFixation (2 * (N / Q) * (Q * s)) (1 / (2 * (N / Q))) =
        (1 - exp (-(2 * Q * s))) / (1 - exp (-(4 * N * s))) := by
      rw [hσ, kimuraFixation_two_mul_mul N s _ hNs,
        show 4 * N * s * (1 / (2 * (N / Q))) = 2 * Q * s by field_simp; ring]
    have hu : kimuraFixation (2 * N * s) (1 / (2 * N)) =
        (1 - exp (-(2 * s))) / (1 - exp (-(4 * N * s))) := by
      rw [kimuraFixation_two_mul_mul N s _ hNs,
        show 4 * N * s * (1 / (2 * N)) = 2 * s by field_simp; ring]
    refine ⟨hu', hu, ?_⟩
    have h2s : 1 - exp (-(2 * s)) ≠ 0 := by
      rw [sub_ne_zero, Ne, eq_comm, exp_eq_one_iff]
      exact fun h => hs (by linarith)
    rw [hu', hu, show 2 * (N / Q) * (Q * μ) = 2 * N * μ by field_simp]
    field_simp

end Domains.Biology.PopulationGenetics.Diffusion
