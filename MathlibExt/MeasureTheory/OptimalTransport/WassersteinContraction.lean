/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.MeasureTheory.OptimalTransport.KantorovichRubinstein
public import MathlibExt.MeasureTheory.OptimalTransport.WassersteinConvergence
public import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric
public import Mathlib.MeasureTheory.Measure.Prokhorov
public import Mathlib.Probability.Kernel.Composition.MeasureComp
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Wasserstein contractions on a compact metric space

Let `X` be a compact metric space with its Borel σ-algebra. A map `T` on the probability measures
on `X` is a contraction for the Wasserstein distance `W_p`, `p ≥ 1`, when
`W_p(T μ, T ν) ≤ c W_p(μ, ν)` for some `c < 1`. Such a map has a unique fixed point `μ₀`, and its
iterates converge to `μ₀` geometrically, `W_p(Tⁿ μ, μ₀) ≤ cⁿ W_p(μ, μ₀)`: the probability measures
on `X` are sequentially compact for weak convergence, which `W_p` metrizes on a compact space, so
a subsequence of the iterates converges, to a fixed point. For `W_1`, the Kantorovich–Rubinstein
formula turns a bound on `∫ ψ dμ - ∫ ψ dν` for every `1`-Lipschitz `ψ` into a bound on
`W_1(μ, ν)`; in particular a Markov kernel that maps `1`-Lipschitz functions to `L`-Lipschitz
functions contracts `W_1` by the factor `L`.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.bind`: the probability measure `μκ`, `B ↦ ∫ κ(x)(B) dμ(x)`,
  of a probability measure `μ` and a Markov kernel `κ`.

## Main results

* `MeasureTheory.Measure.integral_bind`: `∫ f d(μκ) = ∫ (∫ f dκ(x)) dμ(x)` for `f` integrable
  for `μκ`.
* `lintegral_edist_rpow_lt_top`, `wasserstein_lt_top_of_compactSpace`: on a compact metric space
  every finite measure has finite moments, and `W_p` is finite for `p ≥ 1`.
* `wasserstein_one_le_of_forall_lipschitz`: if `∫ ψ dμ - ∫ ψ dν ≤ C` for every `1`-Lipschitz
  `ψ : X → ℝ`, then `W_1(μ, ν) ≤ C`.
* `wasserstein_one_bind_le`: if `x ↦ ∫ ψ dκ(x)` is `L`-Lipschitz for every `1`-Lipschitz `ψ`,
  then `W_1(μκ, νκ) ≤ L W_1(μ, ν)`.
* `exists_fixedPoint_of_wasserstein_contraction`: for `p ≥ 1` and `c < 1`, a map `T` with
  `W_p(T μ, T ν) ≤ c W_p(μ, ν)` has a unique fixed point `μ₀`, and
  `W_p(Tⁿ μ, μ₀) ≤ cⁿ W_p(μ, μ₀)`.

## References

* C. Villani, *Optimal Transport: Old and New*, Grundlehren der mathematischen Wissenschaften
  338, Springer, 2009, Definition 6.1, Remark 6.5 and Theorem 6.9.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology
open scoped ENNReal NNReal

open MathlibExt.MeasureTheory.WassersteinWanted (wasserstein_one_eq_iSup_lipschitz
  tendsto_wasserstein_iff)

namespace MeasureTheory

namespace ProbabilityMeasure

variable {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]

/-- **A probability measure composed with a Markov kernel.** For a probability measure $\mu$ on $X$
and a Markov kernel $\kappa$ from $X$ to $Y$, `μ.bind κ` is the probability measure
$B \mapsto \int \kappa(x)(B)\, d\mu(x)$ on $Y$.

Source: introduced here, for the measure $\mu\kappa$ of a measure $\mu$ and a Markov kernel
$\kappa$, which Mathlib defines as `MeasureTheory.Measure.bind` for measures. -/
noncomputable def bind (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    ProbabilityMeasure Y :=
  ⟨(μ : Measure X).bind κ, inferInstance⟩

/-- **The measure of a composition with a Markov kernel.** For a probability measure $\mu$ on $X$
and a Markov kernel $\kappa$ from $X$ to $Y$, the measure underlying `μ.bind κ` is
`(μ : Measure X).bind κ`.

Source: derived here, from the definition of `MeasureTheory.ProbabilityMeasure.bind`. -/
@[simp]
theorem toMeasure_bind (μ : ProbabilityMeasure X) (κ : Kernel X Y) [IsMarkovKernel κ] :
    (μ.bind κ : Measure Y) = (μ : Measure X).bind κ :=
  rfl

end ProbabilityMeasure

namespace Measure

/-- **Integrals against a measure composed with a kernel.** For a measure $\mu$ on $X$, a kernel
$\kappa$ from $X$ to $Y$, and a function $f : Y \to \mathbb R$ integrable for `μ.bind κ`,
$\int f\, d(\mu.\mathrm{bind}\,\kappa) = \int \big(\int f\, d\kappa(x)\big)\, d\mu(x)$.

Source: derived here, from Mathlib's `ProbabilityTheory.Kernel.integral_comp`, the same identity
for a composition of two kernels. -/
theorem integral_bind {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y] (μ : Measure X)
    (κ : Kernel X Y) {f : Y → ℝ} (hf : Integrable f (μ.bind κ)) :
    ∫ y, f y ∂(μ.bind κ) = ∫ x, ∫ y, f y ∂(κ x) ∂μ := by
  have hf' : Integrable f ((κ ∘ₖ Kernel.const Unit μ) ()) := by
    rwa [← Measure.comp_eq_comp_const_apply]
  change ∫ y, f y ∂(κ ∘ₘ μ) = _
  rw [Measure.comp_eq_comp_const_apply, Kernel.integral_comp hf', Kernel.const_apply]

end Measure

end MeasureTheory

namespace MathlibExt.MeasureTheory.OptimalTransport.Wasserstein

variable {X : Type*} [MetricSpace X] [CompactSpace X] [MeasurableSpace X] [BorelSpace X]

omit [BorelSpace X] in
/-- **Finite moments on a compact metric space.** On a compact metric space $X$, for $x_0 \in X$,
$p \ge 0$ and a finite measure $\mu$, $\int d(x_0, x)^p\, d\mu(x) < \infty$.

Source: derived here, from the boundedness of a compact metric space. -/
theorem lintegral_edist_rpow_lt_top (x₀ : X) {p : ℝ} (hp : 0 ≤ p) (μ : Measure X)
    [IsFiniteMeasure μ] : ∫⁻ x, edist x₀ x ^ p ∂μ < ⊤ := by
  have hb : ∀ x, edist x₀ x ^ p ≤ ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ^ p := by
    intro x
    refine ENNReal.rpow_le_rpow ?_ hp
    rw [edist_dist]
    exact ENNReal.ofReal_le_ofReal
      (Metric.dist_le_diam_of_mem isCompact_univ.isBounded trivial trivial)
  calc ∫⁻ x, edist x₀ x ^ p ∂μ
      ≤ ∫⁻ _, ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ^ p ∂μ := lintegral_mono hb
    _ = ENNReal.ofReal (Metric.diam (Set.univ : Set X)) ^ p * μ Set.univ := lintegral_const _
    _ < ⊤ := ENNReal.mul_lt_top (ENNReal.rpow_lt_top_of_nonneg hp ENNReal.ofReal_ne_top)
        (measure_lt_top μ _)

/-- **Wasserstein distances are finite on a compact metric space.** On a compact metric space with
its Borel σ-algebra, for $p \ge 1$ and probability measures $\mu$ and $\nu$,
$W_p(\mu, \nu) < \infty$.

Source: derived here, from `lintegral_edist_rpow_lt_top` and the finiteness of $W_p$ on
measures with finite $p$-th moments (C. Villani, *Optimal Transport: Old and New*, Springer
2009, after Definition 6.4). -/
theorem wasserstein_lt_top_of_compactSpace {p : ℝ} (hp : 1 ≤ p) (μ ν : ProbabilityMeasure X) :
    wasserstein p μ ν < ⊤ := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
  have hp0 : 0 ≤ p := zero_le_one.trans hp
  exact wasserstein_lt_top hp x₀ (lintegral_edist_rpow_lt_top x₀ hp0 _)
    (lintegral_edist_rpow_lt_top x₀ hp0 _)

/-- A Lipschitz function on a compact metric space is integrable for every finite measure. -/
private theorem integrable_of_lipschitz {L : ℝ≥0} {ψ : X → ℝ} (hψ : LipschitzWith L ψ)
    (μ : Measure X) [IsFiniteMeasure μ] : Integrable ψ μ :=
  (BoundedContinuousFunction.mkOfCompact ⟨ψ, hψ.continuous⟩).integrable μ

/-- **Kantorovich–Rubinstein bound on a compact metric space.** On a compact metric space $X$ with
its Borel σ-algebra, for probability measures $\mu$ and $\nu$ and a real $C$, if
$\int \psi\, d\mu - \int \psi\, d\nu \le C$ for every $1$-Lipschitz function
$\psi : X \to \mathbb R$, then $W_1(\mu, \nu) \le C$.

Source: derived here, from the Kantorovich–Rubinstein formula (C. Villani, *Optimal Transport:
Old and New*, Springer 2009, Remark 6.5, formula (6.3)). -/
theorem wasserstein_one_le_of_forall_lipschitz {μ ν : ProbabilityMeasure X} {C : ℝ}
    (h : ∀ ψ : X → ℝ, LipschitzWith 1 ψ →
      ∫ x, ψ x ∂(μ : Measure X) - ∫ x, ψ x ∂(ν : Measure X) ≤ C) :
    wasserstein 1 μ ν ≤ ENNReal.ofReal C := by
  obtain ⟨x₀⟩ := nonempty_of_isProbabilityMeasure (μ : Measure X)
  have hmom : ∀ ρ : ProbabilityMeasure X, ∫⁻ x, edist x₀ x ∂(ρ : Measure X) < ⊤ := by
    intro ρ
    simpa using lintegral_edist_rpow_lt_top x₀ zero_le_one (ρ : Measure X)
  rw [wasserstein_one_eq_iSup_lipschitz μ ν x₀ (hmom μ) (hmom ν)]
  exact iSup₂_le fun ψ hψ => ENNReal.ofReal_le_ofReal (h ψ hψ)

/-- **Wasserstein contraction by a Markov kernel.** Let $X$ and $Y$ be compact metric spaces with
their Borel σ-algebras, $\kappa$ a Markov kernel from $X$ to $Y$ and $L \ge 0$. If
$x \mapsto \int \psi\, d\kappa(x)$ is $L$-Lipschitz for every $1$-Lipschitz function
$\psi : Y \to \mathbb R$, then $W_1(\mu\kappa, \nu\kappa) \le L\, W_1(\mu, \nu)$, where $\mu\kappa$
is `μ.bind κ`, for all probability measures $\mu$ and $\nu$ on $X$.

Source: derived here, from the Kantorovich–Rubinstein formula (C. Villani, *Optimal Transport:
Old and New*, Springer 2009, Remark 6.5, formula (6.3)). -/
theorem wasserstein_one_bind_le {Y : Type*} [MetricSpace Y] [CompactSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {κ : Kernel X Y} [IsMarkovKernel κ] {L : ℝ≥0}
    (hκ : ∀ ψ : Y → ℝ, LipschitzWith 1 ψ → LipschitzWith L fun x => ∫ y, ψ y ∂(κ x))
    (μ ν : ProbabilityMeasure X) :
    wasserstein 1 (μ.bind κ) (ν.bind κ) ≤ L * wasserstein 1 μ ν := by
  have hfin : wasserstein 1 μ ν ≠ ⊤ := (wasserstein_lt_top_of_compactSpace le_rfl μ ν).ne
  calc wasserstein 1 (μ.bind κ) (ν.bind κ) ≤ ENNReal.ofReal (L * (wasserstein 1 μ ν).toReal) := by
        refine wasserstein_one_le_of_forall_lipschitz fun ψ hψ => ?_
        simp only [ProbabilityMeasure.toMeasure_bind]
        rw [Measure.integral_bind _ _ (integrable_of_lipschitz hψ _),
          Measure.integral_bind _ _ (integrable_of_lipschitz hψ _)]
        have hκψ := hκ ψ hψ
        have h := enorm_integral_sub_le_mul_wasserstein_one hκψ
          (integrable_of_lipschitz hκψ (μ : Measure X))
          (integrable_of_lipschitz hκψ (ν : Measure X))
        have h' := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.coe_ne_top hfin) h
        rw [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] at h'
        exact (le_abs_self _).trans h'
    _ = L * wasserstein 1 μ ν := by
        rw [ENNReal.ofReal_mul L.coe_nonneg, ENNReal.ofReal_toReal hfin, ENNReal.ofReal_coe_nnreal]

/-- **Fixed point of a Wasserstein contraction.** Let $X$ be a nonempty compact metric space with
its Borel σ-algebra, $p \ge 1$, $0 \le c < 1$, and $T$ a map on the probability measures on $X$ with
$W_p(T\mu, T\nu) \le c\, W_p(\mu, \nu)$ for all $\mu$ and $\nu$. Then $T$ has a fixed point $\mu_0$,
every fixed point of $T$ equals $\mu_0$, and $W_p(T^n \mu, \mu_0) \le c^n\, W_p(\mu, \mu_0)$ for
every probability measure $\mu$ and every $n$, where $T^n$ is the $n$-th iterate of $T$.

Source: derived here, from the sequential compactness of the probability measures on $X$ for
weak convergence (Prokhorov's theorem) and the metrization of weak convergence by $W_p$ on a
compact space (C. Villani, *Optimal Transport: Old and New*, Springer 2009, Theorem 6.9). -/
theorem exists_fixedPoint_of_wasserstein_contraction [Nonempty X] {p : ℝ} (hp : 1 ≤ p)
    {T : ProbabilityMeasure X → ProbabilityMeasure X} {c : ℝ≥0} (hc : c < 1)
    (hT : ∀ μ ν, wasserstein p (T μ) (T ν) ≤ c * wasserstein p μ ν) :
    ∃ μ₀, T μ₀ = μ₀ ∧ (∀ μ, T μ = μ → μ = μ₀) ∧
      ∀ μ (n : ℕ), wasserstein p (T^[n] μ) μ₀ ≤ (c : ℝ≥0∞) ^ n * wasserstein p μ μ₀ := by
  have hp0 : 0 < p := zero_lt_one.trans_le hp
  have hfin : ∀ μ ν : ProbabilityMeasure X, wasserstein p μ ν ≠ ⊤ := fun μ ν =>
    (wasserstein_lt_top_of_compactSpace hp μ ν).ne
  have hc' : (c : ℝ≥0∞) < 1 := by exact_mod_cast hc
  have hiter : ∀ (n : ℕ) (μ ν : ProbabilityMeasure X),
      wasserstein p (T^[n] μ) (T^[n] ν) ≤ (c : ℝ≥0∞) ^ n * wasserstein p μ ν := by
    intro n
    induction n with
    | zero => intro μ ν; simp
    | succ n ih =>
      intro μ ν
      rw [Function.iterate_succ_apply', Function.iterate_succ_apply']
      calc wasserstein p (T (T^[n] μ)) (T (T^[n] ν))
          ≤ c * wasserstein p (T^[n] μ) (T^[n] ν) := hT _ _
        _ ≤ c * ((c : ℝ≥0∞) ^ n * wasserstein p μ ν) := by gcongr; exact ih μ ν
        _ = (c : ℝ≥0∞) ^ (n + 1) * wasserstein p μ ν := by rw [pow_succ]; ring
  have hunique : ∀ μ ν, T μ = μ → T ν = ν → μ = ν := by
    intro μ ν hμ hν
    apply eq_of_wasserstein_eq_zero hp
    have h := hT μ ν
    rw [hμ, hν] at h
    by_contra hne
    have hlt : wasserstein p μ ν * c < wasserstein p μ ν * 1 :=
      ENNReal.mul_lt_mul_right hne (hfin μ ν) hc'
    rw [mul_one, mul_comm] at hlt
    exact absurd h (not_le.mpr hlt)
  obtain ⟨x₀⟩ := ‹Nonempty X›
  let μ0 : ProbabilityMeasure X := ⟨Measure.dirac x₀, inferInstance⟩
  let u : ℕ → ProbabilityMeasure X := fun n => T^[n] μ0
  obtain ⟨μ₀, φ, hφ, hlim⟩ := SeqCompactSpace.tendsto_subseq u
  have hmom : ∀ ρ : ProbabilityMeasure X, ∫⁻ x, edist x₀ x ^ p ∂(ρ : Measure X) < ⊤ :=
    fun ρ => lintegral_edist_rpow_lt_top x₀ hp0.le _
  have hmomlim : Tendsto (fun k => ∫⁻ x, edist x₀ x ^ p ∂((u ∘ φ) k : Measure X)) atTop
      (𝓝 (∫⁻ x, edist x₀ x ^ p ∂(μ₀ : Measure X))) := by
    let f : BoundedContinuousFunction X ℝ≥0 := BoundedContinuousFunction.mkOfCompact
      ⟨fun x => nndist x₀ x ^ p,
        (NNReal.continuous_rpow_const hp0.le).comp (continuous_const.nndist continuous_id)⟩
    have hf : ∀ x, ((f x : ℝ≥0) : ℝ≥0∞) = edist x₀ x ^ p := by
      intro x
      change ((nndist x₀ x ^ p : ℝ≥0) : ℝ≥0∞) = edist x₀ x ^ p
      rw [ENNReal.coe_rpow_of_nonneg _ hp0.le, edist_nndist]
    have h := (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto.mp hlim) f
    simpa only [hf] using h
  have hW : Tendsto (fun k => wasserstein p (u (φ k)) μ₀) atTop (𝓝 0) :=
    (tendsto_wasserstein_iff hp x₀ (u ∘ φ) μ₀ (fun k => hmom _) (hmom _)).mpr ⟨hlim, hmomlim⟩
  have hW' : Tendsto (fun k => wasserstein p μ₀ (u (φ k))) atTop (𝓝 0) := by
    simpa only [wasserstein_comm p μ₀] using hW
  have hsucc : ∀ m, u (m + 1) = T (u m) := fun m => Function.iterate_succ_apply' T m _
  have hstep : ∀ m, wasserstein p (u (m + 1)) (u m) ≤
      (c : ℝ≥0∞) ^ m * wasserstein p (u 1) (u 0) := by
    intro m
    have h1 : u (m + 1) = T^[m] (u 1) := by
      change T^[m + 1] μ0 = T^[m] (T^[1] μ0)
      rw [Function.iterate_one]
      exact Function.iterate_succ_apply T m μ0
    have h0 : u m = T^[m] (u 0) := rfl
    rw [h1, h0]
    exact hiter m (u 1) (u 0)
  have hbound : ∀ k, wasserstein p (T μ₀) μ₀ ≤
      c * wasserstein p μ₀ (u (φ k)) + (c : ℝ≥0∞) ^ (φ k) * wasserstein p (u 1) (u 0) +
        wasserstein p (u (φ k)) μ₀ := by
    intro k
    calc wasserstein p (T μ₀) μ₀
        ≤ wasserstein p (T μ₀) (u (φ k + 1)) + wasserstein p (u (φ k + 1)) μ₀ :=
          wasserstein_triangle hp _ _ _
      _ ≤ wasserstein p (T μ₀) (u (φ k + 1)) +
          (wasserstein p (u (φ k + 1)) (u (φ k)) + wasserstein p (u (φ k)) μ₀) := by
          gcongr
          exact wasserstein_triangle hp _ _ _
      _ ≤ c * wasserstein p μ₀ (u (φ k)) +
          ((c : ℝ≥0∞) ^ (φ k) * wasserstein p (u 1) (u 0) + wasserstein p (u (φ k)) μ₀) := by
          gcongr
          · rw [hsucc]
            exact hT _ _
          · exact hstep _
      _ = _ := by rw [add_assoc]
  have hpow : Tendsto (fun k => (c : ℝ≥0∞) ^ (φ k) * wasserstein p (u 1) (u 0)) atTop (𝓝 0) := by
    have h := (ENNReal.Tendsto.mul_const (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hc')
      (Or.inr (hfin (u 1) (u 0)))).comp hφ.tendsto_atTop
    simpa only [zero_mul, Function.comp_def] using h
  have hsum : Tendsto (fun k => c * wasserstein p μ₀ (u (φ k)) +
      (c : ℝ≥0∞) ^ (φ k) * wasserstein p (u 1) (u 0) + wasserstein p (u (φ k)) μ₀) atTop
      (𝓝 0) := by
    have h1 : Tendsto (fun k => (c : ℝ≥0∞) * wasserstein p μ₀ (u (φ k))) atTop
        (𝓝 ((c : ℝ≥0∞) * 0)) := ENNReal.Tendsto.const_mul hW' (Or.inr ENNReal.coe_ne_top)
    have h := (h1.add hpow).add hW
    simpa only [mul_zero, add_zero] using h
  have hfix : T μ₀ = μ₀ :=
    eq_of_wasserstein_eq_zero hp (le_antisymm (ge_of_tendsto' hsum hbound) bot_le)
  refine ⟨μ₀, hfix, fun μ hμ => hunique μ μ₀ hμ hfix, fun μ n => ?_⟩
  calc wasserstein p (T^[n] μ) μ₀ = wasserstein p (T^[n] μ) (T^[n] μ₀) := by
        rw [Function.iterate_fixed hfix]
    _ ≤ (c : ℝ≥0∞) ^ n * wasserstein p μ μ₀ := hiter n μ μ₀

end MathlibExt.MeasureTheory.OptimalTransport.Wasserstein
