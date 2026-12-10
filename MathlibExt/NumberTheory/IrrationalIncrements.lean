/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.NumberTheory.DiophantineApproximation.WeylCriterion
public import Mathlib.NumberTheory.Real.Irrational
import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.SpecialFunctions.Complex.Log
import Mathlib.Tactic
import MathlibExt.Combinatorics.Additive.Sarkozy

/-!
# Uniform distribution from limiting increments and van der Corput differences

## References

* H. L. Montgomery, [*Limiting Distributions*, Chapter 16](https://public.websites.umich.edu/~hlm/math775/ch16.pdf#page=3),
  Theorem 16.2, pp. 555–556, and §16.1.1, Exercise 5, p. 557.
* V. Bergelson and J. Moreira, [*Van der Corput’s Difference Theorem*](https://arxiv.org/pdf/1510.07332v1#page=3),
  Theorem 2.3, p. 3.
* EPFL, [*Equidistribution of polynomial sequences*](https://www.epfl.ch/labs/pde/wp-content/uploads/2020/03/Lecture2.1.pdf),
  Theorem 1.1, p. 1.
-/

open Filter Topology Finset

namespace Real

/-- **Uniform distribution modulo one.** For each half-open subinterval $[a,b)$ of $[0,1)$,
the fraction of the first $N$ fractional parts of the sequence lying in that interval tends to
$b-a$.

Source: V. Bergelson and J. Moreira, [*Van der Corput's Difference Theorem: some modern developments*](https://arxiv.org/pdf/1510.07332v1#page=2),
Definition 2.1, p. 2. -/
@[expose] public def UniformlyDistributedModOne (u : ℕ → ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 → Tendsto (fun N : ℕ ↦
    ((range N).filter (fun n ↦ a ≤ Int.fract (u n) ∧ Int.fract (u n) < b)).card / (N : ℝ))
    atTop (𝓝 (b - a))

private noncomputable def phase (c x : ℝ) : ℂ := Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)

private theorem phase_norm (c x : ℝ) : ‖phase c x‖ = 1 := Complex.norm_exp_ofReal_mul_I _

private theorem phase_add (c x y : ℝ) : phase c (x + y) = phase c x * phase c y := by
  simp [phase, mul_add, add_mul, Complex.exp_add]

private theorem small_mul_unit {f g : ℕ → ℂ} (hf : Tendsto f atTop (𝓝 0)) (hg : ∀ n, ‖g n‖ = 1) :
    Tendsto (fun n ↦ f n * g n) atTop (𝓝 0) := by
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  simpa only [norm_mul, hg, mul_one] using tendsto_zero_iff_norm_tendsto_zero.mp hf

/-- **Uniform distribution from irrational limiting increments.** If $u_{n+1}-u_n$ tends to
an irrational real number, then $(u_n)$ is uniformly distributed modulo one.

Source: H. L. Montgomery, [*Limiting Distributions*, Chapter 16](https://public.websites.umich.edu/~hlm/math775/ch16.pdf#page=5),
§16.1.1, Exercise 5, p. 557. -/
public theorem uniformlyDistributedModOne_of_tendsto_sub {u : ℕ → ℝ} {α : ℝ} (hα : Irrational α)
    (hu : Tendsto (fun n ↦ u (n + 1) - u n) atTop (𝓝 α)) : UniformlyDistributedModOne u := by
  apply (MetaMathlibExt.weyl_criterion _).mpr
  intro h hh
  let c : ℝ := 2 * π * h
  let e := fun n ↦ phase c (u n)
  let z := phase c α
  have hz : z ≠ 1 := by
    intro H
    obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.mp H
    have aux : 2 * π * h * α = k * (2 * π) := by
      simpa [c, Complex.mul_im, Complex.mul_re] using congrArg Complex.im hk
    apply hα.ne_rational k h
    rw [eq_div_iff (Int.cast_ne_zero.mpr hh)]
    apply mul_left_cancel₀ (show (2 * π : ℝ) ≠ 0 by positivity)
    linear_combination aux
  have hcont : Continuous (phase c) := by unfold phase; fun_prop
  have hd := small_mul_unit (tendsto_sub_nhds_zero_iff.mpr (hcont.continuousAt.tendsto.comp hu))
    (fun n ↦ phase_norm c (u n))
  have err : Tendsto (fun n ↦ e (n + 1) - z * e n) atTop (𝓝 0) := by
    convert hd using 1; funext n
    change _ = (phase c (u (n + 1) - u n) - z) * e n
    rw [sub_mul]; congr 1
    change phase c (u (n + 1)) = phase c (u (n + 1) - u n) * phase c (u n)
    rw [← phase_add, sub_add_cancel]
  have hi : Tendsto (fun N : ℕ ↦ (N : ℂ)⁻¹) atTop (𝓝 0) := by
    simpa using (tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop (R := ℝ))).ofReal
  have hb := (small_mul_unit hi (fun n ↦ phase_norm c (u n))).sub (hi.mul_const (e 0))
  have HC := hb.sub err.cesaro_smul
  have hfinal := HC.const_mul (z - 1)⁻¹
  convert hfinal using 1
  · funext N
    simp only [Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      sum_sub_distrib, ← mul_sum]
    have H := sum_range_sub e N
    rw [sum_sub_distrib] at H
    change (1 / (N : ℂ)) * (∑ n ∈ range N, e n) = (z - 1)⁻¹ *
      ((N : ℂ)⁻¹ * e N - (N : ℂ)⁻¹ * e 0 - (N : ℂ)⁻¹ *
        ((∑ n ∈ range N, e (n + 1)) - z * ∑ n ∈ range N, e n))
    rw [show (∑ n ∈ range N, e (n + 1)) = (∑ n ∈ range N, e n) + (e N - e 0) by
      linear_combination H]
    rw [one_div, eq_comm, inv_mul_eq_iff_eq_mul₀ (sub_ne_zero.mpr hz)]; ring
  · simp

/-- **Uniform distribution of an arithmetic progression.** The real sequence $(n\alpha)$ is
uniformly distributed modulo one if and only if $\alpha$ is irrational.

Source: H. L. Montgomery, [*Limiting Distributions*, Chapter 16](https://public.websites.umich.edu/~hlm/math775/ch16.pdf#page=3),
Theorem 16.2 and the converse noted directly after it, pp. 555–556. -/
public theorem uniformlyDistributedModOne_nat_mul_iff (α : ℝ) :
    UniformlyDistributedModOne (fun n : ℕ ↦ n * α) ↔ Irrational α := by
  constructor
  · intro hu ⟨q, hq⟩
    subst α
    have H := (MetaMathlibExt.weyl_criterion _).mp hu (q.den : ℤ) (by exact_mod_cast q.den_pos.ne')
    have hphase (n : ℕ) : phase (2 * π * q.den) (n * (q : ℝ)) = 1 := by
      apply Complex.exp_eq_one_iff.mpr ⟨(n : ℤ) * q.num, ?_⟩
      have hmc : (q : ℂ) * q.den = q.num := by exact_mod_cast q.mul_den_eq_num
      push_cast; linear_combination (2 * (π : ℂ) * n * Complex.I) * hmc
    let S (N : ℕ) := (1 / (N : ℂ)) * ∑ n ∈ range N, phase (2 * π * q.den) (n * (q : ℝ))
    have he : ∀ᶠ N : ℕ in atTop, S N = 1 := by
      filter_upwards [eventually_ne_atTop 0] with N hN
      simp [S, hphase, Nat.cast_ne_zero.mpr hN]
    have H' : Tendsto S atTop (𝓝 0) := by
      simpa only [S, phase, Int.cast_natCast] using H
    exact zero_ne_one (tendsto_nhds_unique H'
      (tendsto_const_nhds.congr' (he.mono fun _ h ↦ h.symm)))
  · intro hα; apply uniformlyDistributedModOne_of_tendsto_sub hα
    simp [Nat.cast_add, add_mul]

/-- **Van der Corput's difference theorem.** If every positive-lag difference sequence
$(u_{n+d}-u_n)_n$ is uniformly distributed modulo one, then $(u_n)_n$ is uniformly distributed
modulo one.

Source: V. Bergelson and J. Moreira, [*Van der Corput's Difference Theorem: some modern developments*](https://arxiv.org/pdf/1510.07332v1#page=3),
Theorem 2.3, p. 3. -/
public theorem uniformlyDistributedModOne_of_differences {u : ℕ → ℝ}
    (hu : ∀ d : ℕ, 0 < d → UniformlyDistributedModOne (fun n ↦ u (n + d) - u n)) :
    UniformlyDistributedModOne u := by
  apply (MetaMathlibExt.weyl_criterion _).mpr
  intro h hh
  let c : ℝ := 2 * π * h
  let ψ (x : ℝ) := Complex.exp (((c * x : ℝ) : ℂ) * Complex.I)
  have hc (x y : ℝ) : inner ℝ (ψ x) (ψ y) = (ψ (x - y)).re := by
    rw [real_inner_comm, real_inner_eq_re_inner ℂ, RCLike.inner_apply]
    simp only [RCLike.re_to_complex, ψ, ← Complex.exp_conj, map_mul, Complex.conj_ofReal,
      Complex.conj_I, ← Complex.exp_add, mul_sub, Complex.ofReal_sub]
    congr 2; ring
  have hc' (d : ℕ) (hd : 1 ≤ d) := (Complex.continuous_re.tendsto 0).comp
    ((MetaMathlibExt.weyl_criterion _).mp (hu d hd) h hh)
  have H := MathlibExt.Combinatorics.Additive.SarkozyWanted.sarkozy_vdc_tendsto
    (fun n ↦ ψ (u n)) 1 zero_le_one (fun _ ↦ (Complex.norm_exp_ofReal_mul_I _).le) (fun d hd ↦ ?_)
  · simpa only [ψ, c, Complex.real_smul, Complex.ofReal_inv, Complex.ofReal_natCast,
      one_div] using H
  · simp only [hc]
    simpa only [ψ, c, Function.comp_def, one_div, ← Complex.ofReal_natCast, ← Complex.ofReal_inv,
      Complex.re_ofReal_mul, Complex.re_sum, Complex.zero_re] using hc' d hd

/-- **Equidistribution of a quadratic sequence.** The fractional parts of
$\alpha n^2+\beta n+\gamma$ are uniformly distributed if $\alpha$ is irrational.

Source: EPFL, [*Equidistribution of polynomial sequences. Another theorem of Weyl*](https://www.epfl.ch/labs/pde/wp-content/uploads/2020/03/Lecture2.1.pdf#page=1),
Theorem 1.1, p. 1, specialized to degree two. -/
public theorem uniformlyDistributedModOne_quadratic {α : ℝ} (hα : Irrational α) (β γ : ℝ) :
    UniformlyDistributedModOne (fun n : ℕ ↦ α * n ^ 2 + β * n + γ) := by
  apply uniformlyDistributedModOne_of_differences
  intro d hd
  have hi := hα.natCast_mul (show 2 * d ≠ 0 by positivity)
  apply uniformlyDistributedModOne_of_tendsto_sub hi
  convert (tendsto_const_nhds (x := ((2 * d : ℕ) : ℝ) * α) (f := atTop (α := ℕ))) using 1
  funext n; push_cast; ring

end Real
