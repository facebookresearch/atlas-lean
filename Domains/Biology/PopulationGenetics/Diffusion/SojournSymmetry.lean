/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Conditional sojourn-time symmetry of beneficial and deleterious fixations

For a semidominant mutation, with genotype fitnesses `1`, `1 + s/2`, `1 + s`, the frequency in
units of `2N` generations follows the diffusion on `[0, 1]` with drift `c x (1 - x)`, `c = N s`,
and variance `x (1 - x)` (`dominanceDrift c (1 / 2)` of
`Domains.Biology.PopulationGenetics.Diffusion.GeneralDiffusion`). Its sojourn density conditioned
on fixation is `G*(p, x) = G(p, x) u(x) / u(p)` (`conditionalGreen`), the Green's function `G`
times the ratio of fixation probabilities `u`. Johri et al. (2021), citing Maruyama and Kimura
(1974), state that for semidominant mutations, conditional on fixation, the time spent in a given
interval of allele frequency is the same for the selection coefficients `+s` and `-s`, and that
the times to fixation are the same. Here this is the identity `G*_{-c} = G*_c`.

With the scale function `S_c(q) = ∫₀^q e^{-2cy} dy`, the substitution `y ↦ q - y` gives
`S_{-c}(q) = e^{2cq} S_c(q)`, and `y ↦ 1 + q - y` gives
`S_{-c}(1) - S_{-c}(q) = e^{2c} e^{2cq} (S_c(1) - S_c(q))`; the scale density changes by
`e^{4cx}`. These factors cancel in `G*`, on either side of the starting point.

## Main results

* `conditionalGreen_dominanceDrift_half_neg`: `G*_{-c}(p, x) = G*_c(p, x)` for every real `c` and
  all `p, x ∈ (0, 1)`.
* `sojourn_symmetry_semidominant`: for a population of effective size `N_e > 1/2` and a mutation
  started from a single copy, at `p = 1/(2N_e)`, the sojourn densities conditioned on fixation
  for `s` and `-s` agree on `(0, 1)`, and so do the mean times to fixation, their integrals.

## Implementation notes

The sojourn density is the analytic one of `GeneralDiffusion` (`conditionalGreen`), in units of
`2N_e` generations; its reading as the expected time spent at each frequency by the process
conditioned on fixation is not formalized there. For general dominance `h`, the source's
Introduction gives Maruyama and Kimura's form, comparing `(+s, h)` with `(-s, 1 - h)`, and its
Methods note that the symmetry does not apply to partially dominant or partially recessive
mutations; nothing is stated here for `h ≠ 1/2`.

## References

* P. Johri, B. Charlesworth, E. K. Howell, M. Lynch and J. D. Jensen, *Revisiting the notion of
  deleterious sweeps*, Genetics 219(3) (2021) iyab094, read in the version on PubMed Central
  (PMC9101445): Abstract, Introduction, and Methods, section "Reduction in diversity due to a
  single sweep".
* T. Maruyama and M. Kimura, *A note on the speed of gene frequency changes in reverse directions
  in a finite population*, Evolution 28 (1974) 161–163, as cited there.
-/

@[expose] public section

set_option autoImplicit false

open Real Set MeasureTheory

namespace Domains.Biology.PopulationGenetics.Diffusion.SojournSymmetry

open MathlibExt.Biology.PopulationGenetics.Diffusion

private theorem dominanceDrift_half (c : ℝ) :
    dominanceDrift c (1 / 2) = fun x => c * x * (1 - x) := by
  funext x
  simp only [dominanceDrift]
  ring

private theorem scaleFunction_eq_integral (c : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    scaleFunction (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) q =
      ∫ y in (0 : ℝ)..q, exp (-2 * c * y) := by
  refine intervalIntegral.integral_congr fun y hy => ?_
  rw [uIcc_of_le hq.1] at hy
  exact scaleDensity_wrightFisher c ⟨hy.1, hy.2.trans hq.2⟩

private theorem integral_exp_neg_left (c q : ℝ) :
    ∫ y in (0 : ℝ)..q, exp (-2 * -c * y) =
      exp (2 * c * q) * ∫ y in (0 : ℝ)..q, exp (-2 * c * y) := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∀ y, exp (2 * c * q) * exp (-2 * c * y) = exp (-2 * -c * (q - y)) := by
    intro y
    rw [← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left (fun y => exp (-2 * -c * y))]
  simp

private theorem integral_exp_neg_right (c q : ℝ) :
    ∫ y in q..(1 : ℝ), exp (-2 * -c * y) =
      exp (2 * c) * exp (2 * c * q) * ∫ y in q..(1 : ℝ), exp (-2 * c * y) := by
  rw [← intervalIntegral.integral_const_mul]
  have h : ∀ y, exp (2 * c) * exp (2 * c * q) * exp (-2 * c * y) =
      exp (-2 * -c * (1 + q - y)) := by
    intro y
    rw [← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [intervalIntegral.integral_comp_sub_left (fun y => exp (-2 * -c * y))]
  ring_nf

private theorem scaleFunction_pos (c : ℝ) {q : ℝ} (hq : q ∈ Ioc (0 : ℝ) 1) :
    0 < scaleFunction (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) q := by
  have h := (isRegularDiffusion_wrightFisher c).strictMonoOn_scaleFunction
    (⟨le_rfl, zero_le_one⟩ : (0 : ℝ) ∈ Icc (0 : ℝ) 1) ⟨hq.1.le, hq.2⟩ hq.1
  simpa [scaleFunction_zero] using h

private theorem scaleFunction_neg (c : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    scaleFunction (fun x => -c * x * (1 - x)) (fun x => x * (1 - x)) q =
      exp (2 * c * q) * scaleFunction (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) q := by
  rw [scaleFunction_eq_integral (-c) hq, scaleFunction_eq_integral c hq, integral_exp_neg_left]

private theorem scaleFunction_one_sub_neg (c : ℝ) {q : ℝ} (hq : q ∈ Icc (0 : ℝ) 1) :
    scaleFunction (fun x => -c * x * (1 - x)) (fun x => x * (1 - x)) 1 -
        scaleFunction (fun x => -c * x * (1 - x)) (fun x => x * (1 - x)) q =
      exp (2 * c) * exp (2 * c * q) *
        (scaleFunction (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) 1 -
          scaleFunction (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) q) := by
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  rw [scaleFunction_eq_integral (-c) h1, scaleFunction_eq_integral (-c) hq,
    scaleFunction_eq_integral c h1, scaleFunction_eq_integral c hq,
    intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun y : ℝ => exp (-2 * -c * y)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun y : ℝ => exp (-2 * -c * y)).intervalIntegrable 0 q),
    intervalIntegral.integral_interval_sub_left
      ((by fun_prop : Continuous fun y : ℝ => exp (-2 * c * y)).intervalIntegrable 0 1)
      ((by fun_prop : Continuous fun y : ℝ => exp (-2 * c * y)).intervalIntegrable 0 q),
    integral_exp_neg_right]

private theorem scaleDensity_neg (c : ℝ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    scaleDensity (fun x => -c * x * (1 - x)) (fun x => x * (1 - x)) x =
      exp (2 * c * x) * exp (2 * c * x) *
        scaleDensity (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) x := by
  rw [scaleDensity_wrightFisher (-c) hx, scaleDensity_wrightFisher c hx, ← Real.exp_add,
    ← Real.exp_add]
  ring_nf

/-- **Sojourn densities conditioned on fixation are even in the selection coefficient.** For real
$c$, consider the diffusion on $[0, 1]$ with drift $c\,x(1-x)$ and variance $x(1-x)$: the
semidominant case $h = 1/2$ of the drift $2c\,x(1-x)(h + (1-2h)x)$ of an allele whose genotypes
with zero, one and two copies have fitnesses $1$, $1 + hs$, $1 + s$, with $c = Ns$ and time in
units of $2N$ generations. Write $S_c(q) = \int_0^q e^{-2cy}\,dy$ for its scale function,
$u_c(q) = S_c(q)/S_c(1)$ for its fixation probability,

$$G_c(p, x) =
  \frac{2\,S_c(\min\{p, x\})\,\bigl(S_c(1) - S_c(\max\{p, x\})\bigr)}{S_c(1)\,x(1-x)\,e^{-2cx}}$$

for its Green's function and $G^*_c(p, x) = G_c(p, x)\,u_c(x)/u_c(p)$ for its sojourn density
conditioned on fixation. Then $G^*_{-c}(p, x) = G^*_c(p, x)$ for all $p, x \in (0, 1)$.

Source's version: for semidominant mutations, conditional on fixation, the time spent in a given
interval of allele frequency is the same for the selection coefficients $+s$ and $-s$.

Source: derived here, for every starting frequency $p$. The source's version is stated, citing
T. Maruyama and M. Kimura, Evolution 28 (1974) 161–163, by P. Johri, B. Charlesworth,
E. K. Howell, M. Lynch and J. D. Jensen, "Revisiting the notion of deleterious sweeps", Genetics
219(3) (2021) iyab094, read in the version on PubMed Central (PMC9101445) (Methods, section
"Reduction in diversity due to a single sweep"). -/
theorem conditionalGreen_dominanceDrift_half_neg (c : ℝ) {p x : ℝ} (hp : p ∈ Ioo (0 : ℝ) 1)
    (hx : x ∈ Ioo (0 : ℝ) 1) :
    conditionalGreen (dominanceDrift (-c) (1 / 2)) (fun x => x * (1 - x)) p x =
      conditionalGreen (dominanceDrift c (1 / 2)) (fun x => x * (1 - x)) p x := by
  have hpI : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hp
  have hxI : x ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self hx
  have h1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hS1 := scaleFunction_pos c (⟨zero_lt_one, le_rfl⟩ : (1 : ℝ) ∈ Ioc (0 : ℝ) 1)
  have hSp := scaleFunction_pos c ⟨hp.1, hp.2.le⟩
  have hSx := scaleFunction_pos c ⟨hx.1, hx.2.le⟩
  have hψ := scaleDensity_pos (fun x => c * x * (1 - x)) (fun x => x * (1 - x)) x
  have ha : x * (1 - x) ≠ 0 := (mul_pos hx.1 (sub_pos.2 hx.2)).ne'
  rw [dominanceDrift_half, dominanceDrift_half]
  simp only [conditionalGreen, greenFunction, fixationProb]
  rcases le_total x p with hxp | hpx
  · rw [min_eq_right hxp, max_eq_left hxp, scaleFunction_one_sub_neg c hpI,
      scaleFunction_neg c hxI, scaleFunction_neg c hpI, scaleFunction_neg c h1,
      scaleDensity_neg c hxI]
    field_simp
  · rw [min_eq_left hpx, max_eq_right hpx, scaleFunction_one_sub_neg c hxI,
      scaleFunction_neg c hxI, scaleFunction_neg c hpI, scaleFunction_neg c h1,
      scaleDensity_neg c hxI]
    field_simp

private theorem conditionalGreen_zero_right (b : ℝ → ℝ) (p : ℝ) :
    conditionalGreen b (fun x => x * (1 - x)) p 0 = 0 := by
  simp [conditionalGreen, greenFunction]

private theorem conditionalGreen_one_right (b : ℝ → ℝ) (p : ℝ) :
    conditionalGreen b (fun x => x * (1 - x)) p 1 = 0 := by
  simp [conditionalGreen, greenFunction]

/-- **Equal sojourn times of semidominant beneficial and deleterious fixations.** Consider the
diffusion approximation of a diploid, randomly mating Wright–Fisher population of effective size
$N_e > 1/2$, and a new autosomal semidominant mutation whose genotypes with zero, one and two
copies have relative fitnesses $1$, $1 + s/2$, $1 + s$. In units of $2N_e$ generations its
frequency follows the diffusion on $[0, 1]$ with drift $N_e s\,x(1-x)$ and variance $x(1-x)$,
started from a single copy, at $p = 1/(2N_e)$. Let $t_s(x) = G_s(p, x)\,u_s(x)/u_s(p)$ be its
sojourn density conditioned on fixation, where $S_s(q) = \int_0^q e^{-2N_e s y}\,dy$,
$u_s(q) = S_s(q)/S_s(1)$ is the fixation probability and

$$G_s(p, x) =
  \frac{2\,S_s(\min\{p, x\})\,\bigl(S_s(1) - S_s(\max\{p, x\})\bigr)}
    {S_s(1)\,x(1-x)\,e^{-2N_e s x}}$$

is the Green's function. Then $t_s(x) = t_{-s}(x)$ for every $x \in (0, 1)$, and the mean times
to fixation $\int_0^1 t_s(x)\,dx$ and $\int_0^1 t_{-s}(x)\,dx$ are equal.

Source: P. Johri, B. Charlesworth, E. K. Howell, M. Lynch and J. D. Jensen, "Revisiting the
notion of deleterious sweeps", Genetics 219(3) (2021) iyab094, read in the version on PubMed
Central (PMC9101445): the symmetry of the sojourn times (Methods, section "Reduction in diversity
due to a single sweep"), citing T. Maruyama and M. Kimura, Evolution 28 (1974) 161–163, and the
equality of the times to fixation (Abstract). -/
theorem sojourn_symmetry_semidominant {Ne : ℝ} (hNe : 1 < 2 * Ne) (s : ℝ) :
    (∀ x ∈ Ioo (0 : ℝ) 1,
      conditionalGreen (dominanceDrift (Ne * -s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x =
        conditionalGreen (dominanceDrift (Ne * s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x) ∧
    ∫ x in (0 : ℝ)..1,
        conditionalGreen (dominanceDrift (Ne * -s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x =
      ∫ x in (0 : ℝ)..1,
        conditionalGreen (dominanceDrift (Ne * s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x := by
  have hpos : 0 < 2 * Ne := by linarith
  have hp : 1 / (2 * Ne) ∈ Ioo (0 : ℝ) 1 := ⟨by positivity, (div_lt_one hpos).2 hNe⟩
  have hpt : ∀ x ∈ Ioo (0 : ℝ) 1,
      conditionalGreen (dominanceDrift (Ne * -s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x =
        conditionalGreen (dominanceDrift (Ne * s) (1 / 2)) (fun x => x * (1 - x)) (1 / (2 * Ne))
          x := fun x hx => by
    rw [mul_neg]
    exact conditionalGreen_dominanceDrift_half_neg (Ne * s) hp hx
  refine ⟨hpt, intervalIntegral.integral_congr fun x hx => ?_⟩
  rw [uIcc_of_le zero_le_one] at hx
  rcases eq_or_lt_of_le hx.1 with h0 | h0
  · subst h0
    rw [conditionalGreen_zero_right, conditionalGreen_zero_right]
  rcases eq_or_lt_of_le hx.2 with h1 | h1
  · subst h1
    rw [conditionalGreen_one_right, conditionalGreen_one_right]
  exact hpt x ⟨h0, h1⟩

end Domains.Biology.PopulationGenetics.Diffusion.SojournSymmetry
