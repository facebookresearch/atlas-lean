/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.BranchingProcess.LampertiOffspring
public import MathlibExt.Probability.BranchingProcess.UnitRateExtinction
public import MathlibExt.Probability.BranchingProcess.PowerBranching
public import Mathlib.Probability.ProductMeasure
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap
import Mathlib.Tactic.Positivity

/-!
# Extinction and spread for Lamperti branching

The time law is specified by conditioning on the first split, not by assigning the claimed
closed form to a survival function. For the spatial comparison the Brownian generator is
one half of the second derivative.
-/

@[expose] public section

open MeasureTheory MathlibExt.Probability MathlibExt.Probability.BranchingTime
open Set Real Filter PowerBranching
open scoped ENNReal NNReal Topology

namespace PopulationDynamics.InfiniteVarianceBranching

private theorem extinction_data {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ}
    (hν : HasLampertiPGF ν μ C γ) (hH : IsFirstSplitLaw ν H) :
    let S := fun t : ℝ => H.real (Ioi (.ofReal t))
    S 0 = 1 ∧ ∀ t ∈ Ici (0 : ℝ), 0 < S t ∧
      HasDerivWithinAt S (-(1 - μ) * S t - C * S t ^ (γ - 1 + 1)) (Ici 0) t := by
  have hγ : 0 ≤ γ := by linarith [hν.exponent.1]
  have ⟨h0, h⟩ := hH.survival_equation (by fun_prop (disch := positivity)) hν.pgf_eq
  refine ⟨h0, fun t ht => ⟨(h t ht).1, (h t ht).2.congr_deriv ?_⟩⟩
  simp only [sub_sub_cancel, sub_add_cancel]
  ring

/-- Suppose the offspring and extinction times have probability laws $\nu,H$ related by the
unit-rate first-split equation, with Lamperti PGF $1-\mu(1-z)+C(1-z)^\gamma$, $1<\gamma<2$,
$0<C$, $\mu-1<C<\mu/\gamma$. If $\mu\ne1$ and $t\ge0$, write $d=\gamma-1$ and $a=1-\mu$.
Then $H((t,\infty])=[e^{-dat}/(1+(C/a)(1-e^{-dat}))]^{1/d}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(a,c). -/
theorem extinction_tail_noncritical {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ t : ℝ}
    (hν : HasLampertiPGF ν μ C γ) (hH : IsFirstSplitLaw ν H) (hμ : μ ≠ 1) (ht : 0 ≤ t) :
    H.real (Ioi (.ofReal t)) = (exp (-(γ - 1) * (1 - μ) * t) /
      (1 + C / (1 - μ) * (1 - exp (-(γ - 1) * (1 - μ) * t)))) ^ (γ - 1)⁻¹ := by
  obtain ⟨h0, h⟩ := extinction_data hν hH
  exact noncritical_solution (sub_ne_zero.mpr hμ.symm) (sub_ne_zero.mpr hν.exponent.1.ne') h0
    (fun x hx => (h x hx).1) (fun x hx => (h x hx).2) ht

/-- If the probability laws of offspring and extinction times obey the unit-rate first-split law
with Lamperti PGF $z+C(1-z)^\gamma$, $1<\gamma<2$ and $0<C<1/\gamma$, the probability of
survival to any $t\ge0$ is $(1+(\gamma-1)Ct)^{-1/(\gamma-1)}$, of Pareto index greater than one.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(b). -/
theorem extinction_tail_critical {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {C γ t : ℝ}
    (hν : HasLampertiPGF ν 1 C γ) (hH : IsFirstSplitLaw ν H) (ht : 0 ≤ t) :
    H.real (Ioi (.ofReal t)) = (1 + (γ - 1) * C * t) ^ (-(γ - 1)⁻¹) ∧ 1 < (γ - 1)⁻¹ := by
  obtain ⟨h0, h⟩ := extinction_data hν hH
  refine ⟨critical_solution (sub_ne_zero.mpr hν.exponent.1.ne') h0 (fun x hx => (h x hx).1)
    (fun x hx => by simpa using (h x hx).2) ht, ?_⟩
  rw [← one_div, lt_div_iff₀ (sub_pos.mpr hν.exponent.1)]
  linarith [hν.exponent.2]

private theorem exp_decay {k : ℝ} (hk : 0 < k) :
    Tendsto (fun t : ℝ => exp (-k * t)) atTop (𝓝 0) := by
  simpa [Function.comp_def, neg_mul] using
    tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hk)

/-- For probability laws $\nu,H$ satisfying the unit-rate first-split equation and Lamperti
PGF $1-\mu(1-z)+C(1-z)^\gamma$ with $1<\gamma<2$, $0<C$, $\mu-1<C<\mu/\gamma$ and
$\mu<1$, the survival tail multiplied by $e^{(1-\mu)t}$ converges to
$(1+C/(1-\mu))^{-1/(\gamma-1)}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(a). -/
theorem extinction_subcritical_asymptotic {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ} (hν : HasLampertiPGF ν μ C γ)
    (hH : IsFirstSplitLaw ν H) (hμ : μ < 1) :
    Tendsto (fun t : ℝ => exp ((1 - μ) * t) * H.real (Ioi (.ofReal t))) atTop
      (𝓝 ((1 + C / (1 - μ)) ^ (-(γ - 1)⁻¹))) := by
  let a := 1 - μ
  let d := γ - 1
  have ha : 0 < a := sub_pos.mpr hμ
  have hd : 0 < d := sub_pos.mpr hν.exponent.1
  have he : Tendsto (fun t : ℝ => exp (-d * a * t)) atTop (𝓝 0) := by
    simpa only [neg_mul] using exp_decay (mul_pos hd ha)
  have hD : Tendsto (fun t : ℝ => 1 + C / a * (1 - exp (-d * a * t))) atTop
      (𝓝 (1 + C / a)) := by
    simpa using (tendsto_const_nhds.add (tendsto_const_nhds.mul (tendsto_const_nhds.sub he)) :
      Tendsto _ atTop (𝓝 ((1 : ℝ) + C / a * (1 - 0))))
  have hc := hν.coefficient_pos
  apply (hD.rpow_const (p := -d⁻¹) (Or.inl (by positivity))).congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [extinction_tail_noncritical hν hH hμ.ne ht]
  change (1 + C / a * (1 - exp (-d * a * t))) ^ (-d⁻¹) = exp (a * t) * _
  have he1 : exp (-d * a * t) ≤ 1 :=
    exp_le_one_iff.mpr (by nlinarith [mul_nonneg (mul_pos hd ha).le ht])
  have hden : 0 < 1 + C / a * (1 - exp (-d * a * t)) := by positivity
  change _ = exp (a * t) * (exp (-d * a * t) / _) ^ d⁻¹
  rw [Real.div_rpow (exp_pos _).le hden.le, ← exp_mul,
    show -d * a * t * d⁻¹ = -(a * t) by field_simp, exp_neg, Real.rpow_neg hden.le]
  field_simp [(exp_pos (a * t)).ne']

/-- For probability laws $\nu,H$ satisfying the unit-rate first-split equation with Lamperti
PGF $1-\mu(1-z)+C(1-z)^\gamma$, $1<\gamma<2$, $0<C$, $\mu-1<C<\mu/\gamma$ and $1<\mu$,
the survival probability tends to $((\mu-1)/C)^{1/(\gamma-1)}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(c). -/
theorem extinction_supercritical_limit {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ} (hν : HasLampertiPGF ν μ C γ)
    (hH : IsFirstSplitLaw ν H) (hμ : 1 < μ) :
    Tendsto (fun t : ℝ => H.real (Ioi (.ofReal t))) atTop (𝓝 (((μ - 1) / C) ^ (γ - 1)⁻¹)) := by
  let b := μ - 1
  let d := γ - 1
  have hb : 0 < b := sub_pos.mpr hμ
  have hd : 0 < d := sub_pos.mpr hν.exponent.1
  have hc := hν.coefficient_pos
  have he := exp_decay (mul_pos hd hb)
  have hl : Tendsto (fun t : ℝ => (1 - C / b) * exp (-(d * b) * t) + C / b) atTop
      (𝓝 (C / b)) := by
    simpa using (tendsto_const_nhds.mul he |>.add tendsto_const_nhds :
      Tendsto _ atTop (𝓝 ((1 - C / b) * 0 + C / b)))
  have hr := (hl.inv₀ (div_pos hc hb).ne').rpow_const (p := d⁻¹) (Or.inr (inv_pos.mpr hd).le)
  rw [inv_div] at hr
  apply hr.congr'
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  rw [extinction_tail_noncritical hν hH hμ.ne' ht]
  have ha : 1 - μ = -b := by dsimp [b]; ring
  rw [ha]
  change _ = (exp (-d * -b * t) / (1 + C / -b * (1 - exp (-d * -b * t)))) ^ d⁻¹
  congr 1
  rw [neg_mul_neg, ← inv_div]
  rw [show -(d * b) * t = -(d * b * t) by ring, exp_neg, div_neg]
  field_simp [(exp_pos (d * b * t)).ne']
  ring

/-- For offspring and extinction-time probability measures satisfying the unit-rate first-split
law with Lamperti PGF $1-\mu(1-z)+C(1-z)^\gamma$, $1<\gamma<2$, $0<C$, and
$\mu-1<C<\mu/\gamma$, if $\mu>1$ the atom at infinity is $((\mu-1)/C)^{1/(\gamma-1)}$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 2(c). -/
theorem nonextinction_mass {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {μ C γ : ℝ} (hν : HasLampertiPGF ν μ C γ)
    (hH : IsFirstSplitLaw ν H) (hμ : 1 < μ) : H.real {⊤} = ((μ - 1) / C) ^ (γ - 1)⁻¹ :=
  tendsto_nhds_unique (survival_limit_mass_top H) (extinction_supercritical_limit hν hH hμ)

/-- For unit-rate first-split offspring and extinction-time probability laws, assume a binary
PGF $\pi_0+\pi_1z+\pi_2z^2$ on $[0,1]$, with nonnegative $\pi_2$ and coefficients summing to
one. Write $\mu=\pi_1+2\pi_2$. In the critical case the survival tail is $1/(1+\pi_2t)$ for
$t\ge0$; below criticality it becomes asymptotic to $e^{-(1-\mu)t}/(1+\pi_2/(1-\mu))$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, Proposition 1(a,b). -/
theorem binary_extinction_comparison {ν : Measure ℕ} [IsProbabilityMeasure ν]
    {H : Measure ℝ≥0∞} [IsProbabilityMeasure H] {p₀ p₁ p₂ : ℝ} (hp₂ : 0 ≤ p₂)
    (hsum : p₀ + p₁ + p₂ = 1) (hH : IsFirstSplitLaw ν H)
    (hν : EqOn (pgf id ν) (fun z => p₀ + p₁ * z + p₂ * z ^ 2) (Icc 0 1)) :
    let μ := p₁ + 2 * p₂
    let S := fun t : ℝ => H.real (Ioi (.ofReal t))
    (μ = 1 → ∀ t ≥ 0, S t = (1 + p₂ * t)⁻¹) ∧
      (μ < 1 → Tendsto (fun t => exp ((1 - μ) * t) * S t) atTop (𝓝 (1 + p₂ / (1 - μ))⁻¹)) := by
  let μ := p₁ + 2 * p₂
  let S := fun t : ℝ => H.real (Ioi (.ofReal t))
  have ⟨h0, h⟩ := hH.survival_equation (by fun_prop) hν
  have hD (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : HasDerivWithinAt S
      (-(1 - μ) * S x - p₂ * S x ^ ((1 : ℝ) + 1)) (Ici 0) x := by
    refine (h x hx).2.congr_deriv ?_
    change 1 - S x - (p₀ + p₁ * (1 - S x) + p₂ * (1 - S x) ^ 2) = _
    rw [show (1 : ℝ) + 1 = 2 by norm_num, Real.rpow_two]
    dsimp only [μ]
    linarith
  have hp (x : ℝ) (hx : x ∈ Ici (0 : ℝ)) : 0 < S x := (h x hx).1
  constructor
  · intro hμ t ht
    have he := critical_solution (d := 1) one_ne_zero h0 hp (C := p₂)
      (fun x hx => by simpa [μ, hμ] using hD x hx) ht
    simpa [Real.rpow_neg_one] using he
  · intro hμ
    have ha : 0 < 1 - μ := sub_pos.mpr hμ
    have hd : 0 < 1 + p₂ / (1 - μ) := by positivity
    have hl : Tendsto (fun t : ℝ => 1 + p₂ / (1 - μ) * (1 - exp (-(1 - μ) * t))) atTop
        (𝓝 (1 + p₂ / (1 - μ))) := by
      simpa using (tendsto_const_nhds.add
        (tendsto_const_nhds.mul (tendsto_const_nhds.sub (exp_decay ha))) :
          Tendsto _ _ (𝓝 ((1 : ℝ) + p₂ / (1 - μ) * (1 - 0))))
    apply (hl.inv₀ hd.ne').congr'
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    have he := noncritical_solution ha.ne' (d := 1) one_ne_zero h0 hp hD ht
    change _ = exp ((1 - μ) * t) * S t
    rw [he]
    simp only [inv_one, Real.rpow_one, neg_mul, exp_neg, div_eq_mul_inv]
    field_simp [(exp_pos ((1 - μ) * t)).ne']

/-- For any real $k,C$, the normalized inverse-square profile $p(x)=(1+kx)^{-2}$ satisfies
$p''(0)/2=C$ exactly when $3k^2=C$.

Sources: Derived here from Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, equation (5).
The equivalence tests the origin equation; it does not identify a Brownian hitting probability. -/
theorem binary_profile_scale_iff (k C : ℝ) :
    (deriv (deriv (fun x : ℝ => (1 + k * x) ^ (-2 : ℝ))) 0 / 2 = C) ↔ 3 * k ^ 2 = C := by
  rw [second_deriv_affine_power (-2) k 0 (by simp)]
  norm_num
  ring_nf

/-- A marking assigns a real lifetime, a natural offspring count, and a continuous displacement
path on nonnegative times to each finite word of natural child indices. Words are reversed:
$j::v$ denotes child $j$ of $v$. Only marks of born particles affect the tree.

Sources: Model of Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3; tree encoding derived here. -/
abbrev Marks := List ℕ → ℝ × ℕ × C(ℝ≥0, ℝ)

/-- Given any marking, the root (empty word) is born; $j::v$ is born exactly when its parent
$v$ is born and $j$ is below that parent's offspring count (zero-based indices).

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, one-ancestor branching model. -/
def born (m : Marks) : List ℕ → Prop
  | [] => True
  | j :: v => born m v ∧ j < (m v).2.1

/-- For a tree marking and any word, add its ancestors' terminal displacements, starting at zero
for the root. Each path is evaluated at its lifetime clamped to nonnegative times. The recursion
is defined even for words that are not born.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, descendant starting positions. -/
noncomputable def displacement (m : Marks) : List ℕ → ℝ
  | [] => 0
  | _ :: v => displacement m v + (m v).2.2 (m v).1.toNNReal

/-- The joint law of the tree's marks: independently at every finite word, sample a unit-rate
exponential lifetime, an offspring count with law $\nu$, and a continuous path with law $W$.
The three coordinates are independent. For probability laws $\nu,W$ this is a probability
measure; the infinite product is zero if its one-word law is not a probability measure.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §§2.1, 3. -/
noncomputable def markLaw (ν : Measure ℕ) (W : Measure C(ℝ≥0, ℝ)) : Measure Marks :=
  Measure.infinitePi (fun _ : List ℕ => (ProbabilityTheory.expMeasure 1).prod (ν.prod W))

/-- The death time attached to a word is the sum of its own lifetime and all its ancestors'
lifetimes in an arbitrary marking. Negative lifetimes are clamped to zero. This value is
computed for every word, but only born words contribute to the tree height.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, continuous-time genealogy. -/
noncomputable def deathTime (m : Marks) : List ℕ → ℝ≥0∞
  | [] => ENNReal.ofReal (m []).1
  | j :: v => deathTime m v + ENNReal.ofReal (m (j :: v)).1

/-- The extinction time of a marking is its tree height: the supremum, in $[0,\infty]$, of
the death times of born particles, including the root. An unbounded set of death times gives
infinity. Indices for unborn particles contribute zero, not their marks' lifetimes.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1, equation (1) and tree height. -/
noncomputable def extinctionTime (m : Marks) : ℝ≥0∞ := by
  classical
  exact ⨆ v : List ℕ, if born m v then deathTime m v else 0

private theorem measurableSet_born (v : List ℕ) : MeasurableSet {m : Marks | born m v} := by
  induction v with
  | nil => simp [born]
  | cons j v ih =>
    exact ih.inter (measurableSet_lt measurable_const (measurable_pi_apply v).snd.fst)

private theorem measurable_deathTime (v : List ℕ) :
    Measurable (fun m : Marks => deathTime m v) := by
  induction v with
  | nil => exact ENNReal.measurable_ofReal.comp (measurable_pi_apply []).fst
  | cons j v ih => exact ih.add (ENNReal.measurable_ofReal.comp (measurable_pi_apply (j :: v)).fst)

/-- Tree height is measurable on the product of word markings, including the value infinity.

Sources: Derived here from the countable-word representation of the tree height in
Avan, Grosjean and Huillet, arXiv:1402.5389v1, §2.1. -/
@[fun_prop] theorem measurable_extinctionTime : Measurable extinctionTime := by
  classical
  exact Measurable.iSup fun v =>
    Measurable.ite (measurableSet_born v) (measurable_deathTime v) measurable_const

/-- The extinction-time law is the pushforward of the independent mark law by tree height. It
is a law on extended nonnegative times, so it retains any atom at infinity. The path law $W$
provides the spatial coordinate of the marks but is not used to compute height.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §§2.1, 3. -/
noncomputable def extinctionLaw (ν : Measure ℕ) (W : Measure C(ℝ≥0, ℝ)) : Measure ℝ≥0∞ :=
  (markLaw ν W).map extinctionTime

/-- If the offspring and path laws are probability measures, the law of the marked tree's
extinction time (including infinite height) has total mass one.

Sources: Derived here for the model in Avan, Grosjean and Huillet, arXiv:1402.5389v1, §§2.1, 3. -/
@[instance] theorem extinctionLaw_isProbabilityMeasure (ν : Measure ℕ) [IsProbabilityMeasure ν]
    (W : Measure C(ℝ≥0, ℝ)) [IsProbabilityMeasure W] :
    IsProbabilityMeasure (extinctionLaw ν W) := by
  letI : IsProbabilityMeasure (ProbabilityTheory.expMeasure 1) :=
    ProbabilityTheory.isProbabilityMeasure_expMeasure zero_lt_one
  letI : IsProbabilityMeasure (markLaw ν W) := by unfold markLaw; infer_instance
  exact (Measure.isProbabilityMeasure_map_iff measurable_extinctionTime.aemeasurable).mpr
    (inferInstanceAs (IsProbabilityMeasure (markLaw ν W)))

/-- For offspring law $\nu$ and path law $W$ on continuous real paths starting from zero,
the hitting probability from $x$ is the real mass of the following event. At every finite
word, sample an independent triple: a unit exponential lifetime, an offspring count of law
$\nu$, and a path of law $W$, also independent within the triple. The empty word is born at
$x$; each born word with count $k$ has children $0,\ldots,k-1$ born at its terminal position.
Some born word's path equals zero between its birth and the end of its lifetime, inclusive.
For Brownian $W$ and probability $\nu$ this is the one-dimensional branching Brownian model.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, definition preceding (5). -/
noncomputable def originHit (ν : Measure ℕ) (W : Measure C(ℝ≥0, ℝ)) (x : ℝ) : ℝ :=
  (markLaw ν W).real {m | ∃ v, born m v ∧ ∃ s : ℝ≥0, (s : ℝ) ≤ (m v).1 ∧
    x + displacement m v + (m v).2.2 s = 0}

/-- The stationary equation and its decreasing first integral for a real profile $p$ on
$[0,\infty)$, with parameters $a,C,\gamma$: $p(0)=1$, $p>0$, $p(\infty)=0$, and
$p''/2=ap+Cp^\gamma$ on $(0,\infty)$. For $a=0$ the derivative on the half-line is
$-2\sqrt{C/(\gamma+1)}p^{1+(\gamma-1)/2}$. Otherwise it is
$-\sqrt{2a}\,p\sqrt{1+2Cp^{\gamma-1}/((\gamma+1)a)}$; the latter is used for $a>0$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, equation (5) and its quadrature. -/
structure SpatialEquation (p : ℝ → ℝ) (a C γ : ℝ) : Prop where
  starts : p 0 = 1
  positive : ∀ x ∈ Ici (0 : ℝ), 0 < p x
  vanishes : Tendsto p atTop (𝓝 0)
  stationary : ∀ x > 0, HasDerivAt (deriv p) (2 * (a * p x + C * p x ^ γ)) x
  firstIntegral : ∀ x ∈ Ici (0 : ℝ), HasDerivWithinAt p (if a = 0 then
    -(2 * sqrt (C / (γ + 1))) * p x ^ ((γ - 1) / 2 + 1) else
    -sqrt (2 * a) * p x * sqrt (1 + 2 * C / ((γ + 1) * a) * p x ^ (γ - 1))) (Ici 0) x

/-- For $1<\gamma$, if a positive normalized profile satisfies the critical stationary equation
and decreasing first integral ($a=0$) and vanishes at infinity, then for each $x\ge0$ it is
$(1+(\gamma-1)\sqrt{C/(\gamma+1)}x)^{-2/(\gamma-1)}$. The square root and powers are real.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, (5) and Proposition 8(b).
The binary specialization $\gamma=2$ uses the normalization in (5). -/
theorem SpatialEquation.critical_spread {p : ℝ → ℝ} {C γ x : ℝ} (h : SpatialEquation p 0 C γ)
    (hγ : 1 < γ) (hx : 0 ≤ x) :
    p x = (1 + (γ - 1) * sqrt (C / (γ + 1)) * x) ^ (-2 / (γ - 1)) := by
  have hd : 0 < (γ - 1) / 2 := by linarith
  have he := critical_solution hd.ne' h.starts h.positive
    (C := 2 * sqrt (C / (γ + 1))) (fun t ht => by simpa using h.firstIntegral t ht) hx
  rw [he, inv_div]
  congr 2 <;> ring

/-- If $a,C>0$, $1<\gamma$ and $p$ satisfies the positive normalized stationary equation and
decreasing first integral on $[0,\infty)$ with $p(\infty)=0$, then $e^{\sqrt{2a}x}p(x)$
tends to a finite strictly positive constant. The scale is independent of $C$ and $\gamma$.

Sources: Avan, Grosjean and Huillet, arXiv:1402.5389v1, §3, Propositions 7(a), 8(a). -/
theorem SpatialEquation.subcritical_spread {p : ℝ → ℝ} {a C γ : ℝ} (h : SpatialEquation p a C γ)
    (ha : 0 < a) (hC : 0 < C) (hγ : 1 < γ) :
    ∃ K : ℝ, 0 < K ∧ Tendsto (fun x : ℝ => exp (sqrt (2 * a) * x) * p x) atTop (𝓝 K) := by
  have hg : 0 < γ + 1 := by linarith
  exact spatial_exponential_tail (c := 2 * C / ((γ + 1) * a)) (by positivity) (sub_pos.mpr hγ)
    h.positive h.vanishes (fun x hx => by simpa [ha.ne'] using h.firstIntegral x hx)

end PopulationDynamics.InfiniteVarianceBranching
