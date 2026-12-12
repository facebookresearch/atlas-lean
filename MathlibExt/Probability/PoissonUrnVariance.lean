/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Probability.Distributions.Poisson.Basic
public import Mathlib.Probability.Moments.Variance
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# The variance profile of Poissonized occupancy

The random count here is the number of occupied boxes, not the error of an estimator. We
work on a countable alphabet of summable intensities; they need not add to one. A dyadic
inversion recovers the entire expected discovery curve from the variance curve.
-/

noncomputable section

namespace ProbabilityTheory.PoissonUrn

open MeasureTheory Filter Finset Real
open scoped Topology ENNReal NNReal

private abbrev hit (x : ℝ) := 1 - exp (-x)
private abbrev cellVar (x : ℝ) := exp (-x) * hit x
private abbrev single (x : ℝ) := x * exp (-x)

private lemma hit_bounds {x : ℝ} (hx : 0 ≤ x) : 0 ≤ hit x ∧ hit x ≤ x := by
  unfold hit
  exact ⟨sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hx)),
    by linarith [Real.add_one_le_exp (-x)]⟩

private lemma var_bounds {x : ℝ} (hx : 0 ≤ x) :
    single (2 * x) / 2 ≤ cellVar x ∧ cellVar x ≤ single x := by
  have e := Real.exp_pos (-x)
  have h : exp (-(2 * x)) = exp (-x) * exp (-x) := by rw [← exp_add]; congr 1; ring
  have bound : x * exp (-x) ≤ hit x := by
    have E : exp x * exp (-x) = 1 := by rw [← exp_add]; simp
    unfold hit; nlinarith [mul_nonneg e.le (sub_nonneg.mpr (Real.add_one_le_exp x))]
  unfold cellVar single; rw [h]
  constructor
  · nlinarith [mul_nonneg e.le (sub_nonneg.mpr bound)]
  · simpa [mul_comm] using mul_le_mul_of_nonneg_left (hit_bounds hx).2 e.le

private lemma var_double (x : ℝ) : cellVar x = hit (2 * x) - hit x := by
  unfold cellVar hit; rw [show -(2 * x) = -x + -x by ring, exp_add]; ring

/-- **Expected discovery curve.** For Poisson box counts with respective means $t p_j$ and
summable nonnegative rates $p_j$, the expected number of occupied boxes is
$M(t)=\sum_j(1-e^{-t p_j})$. The rates may vanish; independence is not needed.

Source: A. Ben-Hamou, S. Boucheron and M. I. Ohannessian, *Concentration inequalities in the
infinite urn scheme for occupancy counts and the missing mass, with applications*,
[§1, pp. 2–3; §3.1.1, Example 1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=3). -/
@[expose] public def discovery (p : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∑' j, (1 - exp (-((t : ℝ) * p j)))

/-- **Variance profile of Poisson occupancy.** For summable nonnegative rates $p_j$, the
profile $V(t)$ is the sum of the one-box variances $e^{-t p_j}(1-e^{-t p_j})$. It is the
variance of the total occupied count for pairwise independent Poisson boxes with means
$t p_j$; Poisson marginals alone need not give this variance.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§7.2.1, proof of Proposition 3.1, p. 29](https://arxiv.org/pdf/1412.8652v3#page=29). -/
@[expose] public def varianceProfile (p : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∑' j, exp (-((t : ℝ) * p j)) * (1 - exp (-((t : ℝ) * p j)))

/-- **Expected singleton count.** For summable nonnegative rates $p_j$ and Poisson counts
with means $t p_j$, the sum of $t p_j e^{-t p_j}$ is the expected number of boxes containing
exactly one point. No independence between boxes is needed.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§1, occupancy expectations, p. 3](https://arxiv.org/pdf/1412.8652v3#page=3). -/
@[expose] public def singletons (p : ℕ → ℝ≥0) (t : ℝ≥0) : ℝ :=
  ∑' j, ((t : ℝ) * p j) * exp (-((t : ℝ) * p j))

private lemma series {p : ℕ → ℝ≥0} (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0) :
    Summable (fun i ↦ hit ((t : ℝ) * p i)) ∧ Summable (fun i ↦ single ((t : ℝ) * p i)) ∧
    Summable (fun i ↦ cellVar ((t : ℝ) * p i)) := by
  have T := hp.mul_left (t : ℝ)
  have n (i) : 0 ≤ (t : ℝ) * p i := mul_nonneg t.coe_nonneg (p i).coe_nonneg
  have S : Summable (fun i ↦ single ((t : ℝ) * p i)) := by
    apply Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (n i) (exp_pos _).le) _ T
    intro i; apply mul_le_of_le_one_right (n i); exact exp_le_one_iff.mpr (neg_nonpos.mpr (n i))
  exact ⟨Summable.of_nonneg_of_le (fun i ↦ (hit_bounds (n i)).1) (fun i ↦ (hit_bounds (n i)).2) T,
    S, Summable.of_nonneg_of_le (fun i ↦ mul_nonneg (exp_pos _).le (hit_bounds (n i)).1)
      (fun i ↦ (var_bounds (n i)).2) S⟩

/-- **Doubling identity and singleton bounds.** For summable nonnegative intensities, the
variance profile satisfies $V(t)=M(2t)-M(t)$. It lies between half the expected singleton
count at $2t$ and the expected singleton count at $t$, also when $t=0$.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, Proposition 3.1 and Example 1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=8),
for the singleton bounds. Gnedin, Hansen and Pitman, [*Notes on the occupancy problem with
infinitely many boxes*, §2, (6), p. 150](https://arxiv.org/pdf/math/0701718v2#page=5),
give the doubling identity and discuss rescaling a finite total intensity. -/
public theorem varianceProfile_eq_and_bounds (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ)))
    (t : ℝ≥0) : varianceProfile p t = discovery p (2 * t) - discovery p t ∧
      singletons p (2 * t) / 2 ≤ varianceProfile p t ∧ varianceProfile p t ≤ singletons p t := by
  obtain ⟨m, s, v⟩ := series hp t; obtain ⟨m', s', _⟩ := series hp (2 * t)
  have E (j : ℕ) : ((2 * t : ℝ≥0) : ℝ) * p j = 2 * ((t : ℝ) * p j) := by push_cast; ring
  have top := v.tsum_le_tsum (fun i ↦ (var_bounds (mul_nonneg t.coe_nonneg (p i).coe_nonneg)).2) s
  refine ⟨?_, ?_, top⟩
  · unfold discovery varianceProfile; rw [← m'.tsum_sub m]; apply tsum_congr
    intro j; rw [E]; exact var_double _
  · unfold singletons varianceProfile; rw [div_eq_mul_inv, ← tsum_mul_right]
    apply (s'.mul_right _).tsum_le_tsum _ v; intro j; rw [E]
    exact (var_bounds (mul_nonneg t.coe_nonneg (p j).coe_nonneg)).1

/-- **Number of boxes meeting a count condition.** Count boxes whose integer occupancies
belong to $A$. This real indicator sum gives the number of matching boxes when that set
is finite; a divergent real sum is assigned zero, not infinite cardinality. For Poisson
marginals with finite total intensity and $0\notin A$, the set is finite almost surely.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§1, occupancy counts, p. 2](https://arxiv.org/pdf/1412.8652v3#page=2), for occupied boxes and
boxes hit exactly $r$ times. The event-set notation is used here. -/
@[expose] public def boxCount {Ω : Type*} (C : ℕ → Ω → ℕ) (A : Set ℕ) (ω : Ω) : ℝ :=
  ∑' i, A.indicator (fun _ ↦ (1 : ℝ)) (C i ω)

private lemma box_integral {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : Ω → ℕ}
    {m : ℝ≥0} (hC : HasLaw C (poissonMeasure m) μ) (A : Set ℕ) :
    (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (C ω) ∂μ) = (poissonMeasure m).real A := by
  rw [show (∫ ω, A.indicator (fun _ ↦ (1 : ℝ)) (C ω) ∂μ) = _ from
    hC.integral_comp (f := A.indicator (fun _ ↦ (1 : ℝ))) .of_discrete]
  exact integral_indicator_one A.to_countable.measurableSet

private lemma box_lp {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {C : Ω → ℕ}
    {m : ℝ≥0} (hC : HasLaw C (poissonMeasure m) μ) (A : Set ℕ) :
    MemLp (fun ω ↦ A.indicator (fun _ ↦ (1 : ℝ)) (C ω)) 2 μ :=
  hC.memLp_comp (memLp_indicator_const _ A.to_countable.measurableSet.nullMeasurableSet _
    (.inr (measure_ne_top _ _)))

private lemma countable_mct {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {f : ℕ → Ω → ℝ}
    {F : Ω → ℝ} {c : ℝ} (hf : ∀ n, Integrable (f n) μ) (hn : ∀ n x, 0 ≤ f n x)
    (mon : ∀ x, Monotone (fun n ↦ f n x)) (lim : ∀ᵐ x ∂μ, Tendsto (fun n ↦ f n x) atTop (𝓝 (F x)))
    (means : Tendsto (fun n ↦ ∫ x, f n x ∂μ) atTop (𝓝 c)) : Integrable F μ ∧ (∫ x, F x ∂μ) = c := by
  have fm := aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (hf n).1) lim
  have fn : 0 ≤ᵐ[μ] F := lim.mono fun x hx ↦ ge_of_tendsto' hx (fun n ↦ hn n x)
  have l := lintegral_tendsto_of_tendsto_of_monotone
    (fun n ↦ (hf n).aemeasurable.ennreal_ofReal) (.of_forall fun x ↦ fun i j hij ↦
      ENNReal.ofReal_le_ofReal (mon x hij)) (lim.mono fun x hx ↦ ENNReal.tendsto_ofReal hx)
  have e (n) := ofReal_integral_eq_lintegral_ofReal (hf n) (.of_forall (hn n))
  have e' : ENNReal.ofReal c = ∫⁻ x, ENNReal.ofReal (F x) ∂μ := tendsto_nhds_unique
    (ENNReal.tendsto_ofReal means) (l.congr (fun n ↦ (e n).symm))
  have fi : Integrable F μ := ⟨fm, (hasFiniteIntegral_iff_ofReal fn).2 (e' ▸ ENNReal.ofReal_lt_top)⟩
  have convergence := integral_tendsto_of_tendsto_of_monotone hf fi (.of_forall mon) lim
  exact ⟨fi, tendsto_nhds_unique convergence means⟩

private lemma occupied_prob (m : ℝ≥0) : (poissonMeasure m).real (({0} : Set ℕ)ᶜ) = hit m := by
  rw [probReal_compl_eq_one_sub (measurableSet_singleton _), poissonMeasure_real_singleton]
  simp [hit]

private lemma single_prob (m : ℝ≥0) : (poissonMeasure m).real {1} = single m := by
  simp [poissonMeasure_real_singleton, single, mul_comm]

/-- **Only finitely many Poisson boxes are occupied almost surely.** For a sequence of
Poisson counts whose nonnegative means have finite sum, almost surely the counts vanish
outside a finite set of boxes. The counts need not be independent.

Source: Gnedin, Hansen and Pitman, [§2, p. 150](https://arxiv.org/pdf/math/0701718v2#page=5),
for the Poisson allocation model. The marginal-only conclusion follows from the first
Borel–Cantelli lemma since $1-e^{-m_j}\le m_j$. -/
public theorem ae_finite_occupied {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {m : ℕ → ℝ≥0} (hm : Summable (fun j ↦ (m j : ℝ))) {C : ℕ → Ω → ℕ}
    (law : ∀ j, HasLaw (C j) (poissonMeasure (m j)) P) :
    ∀ᵐ ω ∂P, Function.HasFiniteSupport (fun j ↦ C j ω) := by
  have h (j : ℕ) : P {ω | C j ω ≠ 0} ≤ ENNReal.ofReal (m j) := by
    rw [(law j).measure_eq (p := (· ≠ 0)) (.of_discrete)]
    change (poissonMeasure (m j)) ({0} : Set ℕ)ᶜ ≤ _
    rw [← ofReal_measureReal (measure_ne_top _ _), occupied_prob]
    exact ENNReal.ofReal_le_ofReal (hit_bounds (m j).coe_nonneg).2
  apply ae_finite_setOfPred_mem (s := fun j ↦ {ω | C j ω ≠ 0})
  exact ((tsum_le_tsum h).trans_lt (by
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun j ↦ (m j).coe_nonneg) hm]; finiteness)).ne

/-- **Mean occupied and singleton counts.** In a countable collection of Poisson boxes with
means $t p_j$ and summable intensities, the expected numbers of occupied and singleton boxes
are $M(t)$ and $S(t)$ respectively. Independence between boxes is unnecessary for these means.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§1, pp. 2–3; §3.1.1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=3),
for normalized frequencies. -/
public theorem mean_boxCounts {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0)
    (C : ℕ → Ω → ℕ)
    (law : ∀ i, HasLaw (C i) (poissonMeasure (t * p i)) P) :
    (∫ ω, boxCount C {0}ᶜ ω ∂P) = discovery p t ∧
      (∫ ω, boxCount C {1} ω ∂P) = singletons p t := by
  have integral (A : Set ℕ) (s : Summable (fun i ↦ (poissonMeasure (t * p i)).real A)) :
      (∫ ω, boxCount C A ω ∂P) = ∑' i, (poissonMeasure (t * p i)).real A := by
    let F i ω := A.indicator (fun _ ↦ (1 : ℝ)) (C i ω)
    have non i ω : 0 ≤ F i ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
    have absmean i : (∫ ω, ‖F i ω‖ ∂P) = (poissonMeasure (t * p i)).real A := by
      simpa [Real.norm_of_nonneg (non i _), F] using box_integral (law i) A
    have g := integral_tsum_of_summable_integral_norm
      (fun i ↦ (box_lp (law i) A).integrable one_le_two) (F := F) (by simpa only [absmean] using s)
    simpa only [boxCount, F, box_integral (law _) A] using g.symm
  obtain ⟨m, s, _⟩ := series hp t
  exact ⟨by simpa only [occupied_prob, NNReal.coe_mul, discovery] using
              integral {0}ᶜ (by simpa only [occupied_prob, NNReal.coe_mul] using m),
    by simpa only [single_prob, NNReal.coe_mul, singletons, single] using
              integral {1} (by simpa only [single_prob, NNReal.coe_mul] using s)⟩

/-- **Countably many pairwise independent Poisson boxes.** The total number of occupied
boxes is square-integrable. Its variance is $V(t)$, the sum of the one-box Bernoulli variances.
The intensities need only be summable.

Source: Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, Example 1, pp. 8–9](https://arxiv.org/pdf/1412.8652v3#page=8), for independent
Poissonized counts. The pairwise formulation is used here. -/
public theorem variance_boxCount {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0)
    (C : ℕ → Ω → ℕ)
    (law : ∀ i, HasLaw (C i) (poissonMeasure (t * p i)) P)
    (ind : Pairwise (fun i j ↦ IndepFun (C i) (C j) P)) :
    MemLp (boxCount C {0}ᶜ) 2 P ∧ variance (boxCount C {0}ᶜ) P = varianceProfile p t := by
  classical
  let A := ({0} : Set ℕ)ᶜ
  let F i ω := A.indicator (fun _ ↦ (1 : ℝ)) (C i ω)
  let S (n : ℕ) := ∑ i ∈ range n, F i
  let K := boxCount C A
  let m (i : ℕ) := hit ((t : ℝ) * p i)
  let v (i : ℕ) := cellVar ((t : ℝ) * p i)
  obtain ⟨ms, _, vs⟩ := series hp t
  have lp i : MemLp (F i) 2 P := box_lp (law i) A
  have sn n : MemLp (S n) 2 P := memLp_finsetSum' (range n) (fun i _ ↦ lp i)
  have fpos i ω : 0 ≤ F i ω := Set.indicator_nonneg (fun _ _ ↦ zero_le_one) _
  have mn i : (∫ ω, F i ω ∂P) = m i := (box_integral (law i) A).trans (occupied_prob _)
  have sq i : F i ^ 2 = F i := by ext ω; by_cases h : C i ω ∈ A <;> simp [F, Set.indicator_apply, h]
  have vn i : variance (F i) P = v i := by
    rw [variance_eq_sub (lp i), sq, mn]; dsimp [v, cellVar, m, hit]; ring
  have fm n : (∫ ω, S n ω ∂P) = ∑ i ∈ range n, m i := by
    simp only [S, Finset.sum_apply,
      integral_finsetSum _ (fun i _ ↦ (lp i).integrable one_le_two), mn]
  have fv n : variance (S n) P = ∑ i ∈ range n, v i := by
    change variance (∑ i ∈ range n, F i) P = _
    rw [IndepFun.variance_sum (fun i _ ↦ lp i) (fun i _ j _ h ↦
      (ind h).comp (measurable_of_countable (A.indicator (fun _ ↦ (1 : ℝ))))
        (measurable_of_countable (A.indicator (fun _ ↦ (1 : ℝ)))))]; simp_rw [vn]
  have e n : (∫ ω, (S n ω) ^ 2 ∂P) = ∑ i ∈ range n, v i + (∑ i ∈ range n, m i) ^ 2 := by
    rw [← fm, ← fv, variance_eq_sub (sn n)]; simp
  have rates : Summable (fun i ↦ ((t * p i : ℝ≥0) : ℝ)) := hp.mul_left _
  have lim : ∀ᵐ ω ∂P, Tendsto (fun n ↦ S n ω) atTop (𝓝 (K ω)) := by
    filter_upwards [ae_finite_occupied rates law] with ω hω
    have hF : Function.HasFiniteSupport (fun i ↦ F i ω) := by
      apply hω.subset; intro i hi
      change C i ω ≠ 0; intro hz; apply hi
      simp [F, A, hz]
    simpa [S, K, boxCount, F] using (summable_of_hasFiniteSupport hF).tendsto_sum_tsum_nat
  have mon (ω : Ω) : Monotone (fun n ↦ S n ω) := by
    apply monotone_nat_of_le_succ; intro n; simp [S, sum_range_succ, fpos]
  have spos n ω : 0 ≤ S n ω := by
    simp only [S, Finset.sum_apply]; exact sum_nonneg fun i _ ↦ fpos i ω
  have mean := (mean_boxCounts p hp t C law).1
  have f2 : ∀ n, Integrable (fun ω ↦ (S n ω) ^ 2) P := fun n ↦
    (memLp_two_iff_integrable_sq (sn n).aestronglyMeasurable).1 (sn n)
  have limit2 : Tendsto (fun n ↦ ∫ ω, (S n ω) ^ 2 ∂P)
      atTop (𝓝 (varianceProfile p t + discovery p t ^ 2)) := by
    simp only [e]; exact vs.tendsto_sum_tsum_nat.add (ms.tendsto_sum_tsum_nat.pow 2)
  have ⟨int2, mom2⟩ := countable_mct f2 (fun n ω ↦ sq_nonneg _) (fun ω i j hij ↦
    pow_le_pow_left₀ (spos _ _) (mon ω hij) 2) (lim.mono fun ω h ↦ h.pow 2) limit2
  have tot : MemLp K 2 P := (memLp_two_iff_integrable_sq
    (aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ (sn n).aestronglyMeasurable) lim)).2 int2
  refine ⟨tot, ?_⟩; rw [variance_eq_sub tot, mean]; change (∫ ω, (K ω) ^ 2 ∂P) - _ = _
  rw [mom2]; ring

private lemma discovery_bounds (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0) :
    0 ≤ discovery p t ∧ discovery p t ≤ (t : ℝ) * ∑' i, (p i : ℝ) := by
  have n i : 0 ≤ (t : ℝ) * p i := mul_nonneg t.coe_nonneg (p i).coe_nonneg
  refine ⟨tsum_nonneg (fun i ↦ (hit_bounds (n i)).1), ?_⟩
  rw [← tsum_mul_left]; exact (series hp t).1.tsum_le_tsum (fun i ↦ (hit_bounds (n i)).2)
    (hp.mul_left _)

private lemma variance_nonneg (p : ℕ → ℝ≥0) (t : ℝ≥0) : 0 ≤ varianceProfile p t :=
  tsum_nonneg fun j ↦ mul_nonneg (exp_pos _).le
    (hit_bounds (mul_nonneg t.coe_nonneg (p j).coe_nonneg)).1

private def scale (t : ℝ≥0) (n : ℕ) : ℝ≥0 := t * (1 / 2 : ℝ≥0) ^ n

private lemma scale_next (t : ℝ≥0) (n : ℕ) : 2 * scale t (n + 1) = scale t n := by
  dsimp [scale]; rw [pow_succ]; ring_nf

private lemma telescopes (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0) (n : ℕ) :
    ∑ k ∈ range n, varianceProfile p (scale t (k + 1)) =
      discovery p t - discovery p (scale t n) := by
  induction n with
  | zero => simp [scale]
  | succ n ih => rw [sum_range_succ, ih, (varianceProfile_eq_and_bounds p hp _).1, scale_next]; ring

/-- **Finite dyadic reconstruction.** For summable nonnegative rates, subtract the first $n$
variance-profile values at the successive halvings of $t$ from $M(t)$. The remainder is exactly
$M(t/2^n)$ and is nonnegative and at most $(t/2^n)\sum_j p_j$.

Source: derived here from the doubling identity of Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, pp. 8–9](https://arxiv.org/pdf/1412.8652v3#page=9). -/
public theorem dyadic_remainder (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ)))
    (t : ℝ≥0) (n : ℕ) :
    let u := t * (1 / 2 : ℝ≥0) ^ n
    discovery p t - ∑ k ∈ range n, varianceProfile p (t * (1 / 2 : ℝ≥0) ^ (k + 1)) = discovery p u ∧
      0 ≤ discovery p u ∧ discovery p u ≤ (u : ℝ) * ∑' i, (p i : ℝ) := by
  change discovery p t - (∑ k ∈ range n, varianceProfile p (scale t (k + 1))) = _ ∧ _
  rw [telescopes p hp, sub_sub_cancel]; exact ⟨rfl, discovery_bounds p hp _⟩

/-- **Recover the mean discovery curve from its variances.** For summable nonnegative rates,
the sum of $V(t/2^k)$ over all positive integers $k$ converges to $M(t)$, even for $t=0$.

Source: proved here from the doubling identity in Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, pp. 8–9](https://arxiv.org/pdf/1412.8652v3#page=9). -/
public theorem hasSum_dyadic_variances (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ)))
    (t : ℝ≥0) :
    HasSum (fun k : ℕ ↦ varianceProfile p (t * (1 / 2 : ℝ≥0) ^ (k + 1))) (discovery p t) := by
  have S : Tendsto (fun k : ℕ ↦ (scale t k : ℝ)) atTop (𝓝 0) := by
    simpa [scale] using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : 0 ≤ (1 / 2 : ℝ))
      (by norm_num)).const_mul (t : ℝ)
  have vanish : Tendsto (fun k ↦ discovery p (scale t k)) atTop (𝓝 0) :=
    squeeze_zero (fun k ↦ (discovery_bounds p hp _).1) (fun k ↦ (discovery_bounds p hp _).2)
      (by simpa using S.mul_const (∑' i, (p i : ℝ)))
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ variance_nonneg p (scale t (k + 1))) _).2
  change Tendsto (fun n ↦ ∑ k ∈ range n, varianceProfile p (scale t (k + 1))) _ _
  simp_rw [telescopes p hp]; simpa using (tendsto_const_nhds (x := discovery p t)).sub vanish

/-- **Small-exposure error bound for the variance.** Let the rates be summable and nonnegative,
and write $L=\sum_j p_j$. For every
exposure $t\ge0$, the gap $tL-V(t)$ lies between zero and $2t^2L^2$. In particular the
linear coefficient at zero does not depend on how the intensity is split among boxes.

Source: the quadratic bound is proved here using the singleton bounds of Ben-Hamou,
Boucheron and Ohannessian, [Proposition 3.1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=8). -/
public theorem varianceProfile_linear_error (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ)))
    (t : ℝ≥0) : let L := ∑' i, (p i : ℝ)
    0 ≤ (t : ℝ) * L - varianceProfile p t ∧
      (t : ℝ) * L - varianceProfile p t ≤ 2 * ((t : ℝ) * L) ^ 2 := by
  let x (i : ℕ) : ℝ := t * p i
  let T := (t : ℝ) * ∑' i, (p i : ℝ)
  have nn (i) : 0 ≤ x i := mul_nonneg t.coe_nonneg (p i).coe_nonneg
  have xs : Summable x := hp.mul_left (t : ℝ)
  have total : ∑' i, x i = T := tsum_mul_left
  have leT i : x i ≤ T := total ▸ xs.le_tsum i (fun j _ ↦ nn j)
  have V : Summable (fun i ↦ cellVar (x i)) := (series hp t).2.2
  have upper (i) : cellVar (x i) ≤ x i := (var_bounds (nn i)).2.trans
    (mul_le_of_le_one_right (nn i) (exp_le_one_iff.mpr (neg_nonpos.mpr (nn i))))
  change 0 ≤ T - (∑' i, cellVar (x i)) ∧ T - (∑' i, cellVar (x i)) ≤ 2 * T ^ 2
  refine ⟨sub_nonneg.mpr ((V.tsum_le_tsum upper xs).trans_eq total), ?_⟩
  have lo i : x i - cellVar (x i) ≤ (2 * T) * x i := by
    have L := (var_bounds (nn i)).1
    dsimp only [single] at L
    have e := mul_nonneg (nn i) (sub_nonneg.mpr (Real.add_one_le_exp (-(2 * x i))))
    nlinarith only [L, e, mul_nonneg (nn i) (sub_nonneg.mpr (leT i))]
  calc T - (∑' i, cellVar (x i)) = (∑' i, (x i - cellVar (x i))) := by rw [xs.tsum_sub V, total]
       _ ≤ ∑' i, (2 * T) * x i := (xs.sub V).tsum_le_tsum lo (xs.mul_left _)
       _ = _ := by rw [tsum_mul_left, total]; ring


private def largeScale (t : ℝ≥0) (k : ℕ) := t * 2 ^ k

private lemma rise (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) (t : ℝ≥0) (n : ℕ) :
    ∑ k ∈ range n, varianceProfile p (largeScale t k) =
      discovery p (largeScale t n) - discovery p t := by
  have eq k : largeScale t (k + 1) = 2 * largeScale t k := by
    dsimp [largeScale]; rw [pow_succ]; ring
  induction n with
  | zero => simp [largeScale]
  | succ n ih => rw [sum_range_succ, ih, (varianceProfile_eq_and_bounds p hp _).1, eq]; ring

private lemma hit_largeScale {t a : ℝ≥0} (ht : 0 < t) (ha : 0 < a) :
    Tendsto (fun k ↦ hit ((largeScale t k : ℝ) * a)) atTop (𝓝 1) := by
  have A := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1 : ℝ) < 2)).const_mul_atTop
    (show 0 < (t : ℝ) from ht)).atTop_mul_const (show 0 < (a : ℝ) from ha)
  simpa [largeScale, hit, Function.comp_def] using
    (tendsto_const_nhds (x := (1 : ℝ))).sub (Real.tendsto_exp_neg_atTop_nhds_zero.comp A)

/-- **Recover the size of a finite active alphabet.** With only finitely many positive rates,
at any positive starting exposure,
the series of variances at successive doublings sums to the number of positive-intensity
boxes minus the expected number already occupied at that exposure.

Source: derived here from the Poisson doubling identity in Ben-Hamou, Boucheron and
Ohannessian, [§3.1.1, pp. 8–9](https://arxiv.org/pdf/1412.8652v3#page=9). -/
public theorem hasSum_doubling_of_finite (p : ℕ → ℝ≥0) (hf : (Function.support p).Finite)
    {t : ℝ≥0} (ht : 0 < t) : HasSum (fun k : ℕ ↦ varianceProfile p (t * 2 ^ k))
      ((hf.toFinset.card : ℝ) - discovery p t) := by
  classical
  have hp : Summable (fun i ↦ (p i : ℝ)) :=
    summable_of_hasFiniteSupport (hf.subset (by simp [Function.support]))
  have limit : Tendsto (fun n ↦ discovery p (largeScale t n)) atTop (𝓝 (hf.toFinset.card : ℝ)) := by
    have val n : discovery p (largeScale t n) =
        ∑ i ∈ hf.toFinset, hit ((largeScale t n : ℝ) * p i) := by
      apply tsum_eq_sum; intro i hi
      have z : p i = 0 := by simpa [Set.Finite.mem_toFinset, Function.mem_support] using hi
      simp [z]
    simp_rw [val]; simpa using (tendsto_finsetSum hf.toFinset (fun i hi ↦ hit_largeScale ht
      (pos_iff_ne_zero.mpr ((hf.mem_toFinset.mp hi) : p i ≠ 0))))
  apply (hasSum_iff_tendsto_nat_of_nonneg (fun k ↦ variance_nonneg p (largeScale t k)) _).2
  change Tendsto (fun n ↦ ∑ k ∈ range n, varianceProfile p (largeScale t k)) _ _
  simp_rw [rise p hp]; exact limit.sub_const _

/-- **An infinite active alphabet is detected by dyadic variance.** For summable
intensities and positive initial exposure, the variances at $t,2t,4t,\ldots$ have a finite
sum exactly when only finitely many boxes have positive intensity.

Source: proved here from the doubling identity in Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, pp. 8–9](https://arxiv.org/pdf/1412.8652v3#page=9). -/
public theorem summable_doubling_iff (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ)))
    {t : ℝ≥0} (ht : 0 < t) : Summable (fun n : ℕ ↦ varianceProfile p (t * 2 ^ n)) ↔
      (Function.support p).Finite := by
  classical
  refine ⟨fun H ↦ ?_, fun h ↦ (hasSum_doubling_of_finite p h ht).summable⟩
  by_contra inf
  let Q := ∑' n, varianceProfile p (largeScale t n)
  obtain ⟨m, hm⟩ := exists_nat_gt (Q + discovery p t)
  obtain ⟨s, hs, card⟩ := (show (Function.support p).Infinite from inf).exists_subset_card_eq m
  have L : Tendsto (fun n ↦ ∑ i ∈ s, hit ((largeScale t n : ℝ) * p i)) atTop (𝓝 (m : ℝ)) := by
    simpa [card] using (tendsto_finsetSum s fun i hi ↦ hit_largeScale ht
      (pos_iff_ne_zero.mpr (hs hi : p i ≠ 0)))
  apply hm.not_ge (le_of_tendsto' L (fun n ↦ ?_))
  have part := H.sum_le_tsum (range n) (fun k _ ↦ variance_nonneg p (largeScale t k))
  change (∑ k ∈ range n, varianceProfile p (largeScale t k)) ≤ Q at part
  rw [rise p hp] at part
  exact ((series hp _).1.sum_le_tsum s (fun j _ ↦ (hit_bounds
    (mul_nonneg (largeScale t n).coe_nonneg (p j).coe_nonneg)).1)).trans (sub_le_iff_le_add.mp part)


/-- **Total intensity from the variance near zero.** For summable nonnegative rates, as
exposure decreases to zero through positive values, $V(t)/t$ tends to the total intensity.
Neither unit total intensity nor finite support is required.

Source: deduced here from the singleton bounds of Ben-Hamou, Boucheron and Ohannessian,
[§3.1.1, Proposition 3.1, p. 8](https://arxiv.org/pdf/1412.8652v3#page=8). -/
public theorem tendsto_varianceProfile_div (p : ℕ → ℝ≥0) (hp : Summable (fun i ↦ (p i : ℝ))) :
    Tendsto (fun t : ℝ≥0 ↦ varianceProfile p t / (t : ℝ)) (𝓝[>] 0) (𝓝 (∑' j, (p j : ℝ))) := by
  let L := ∑' j, (p j : ℝ)
  have T : Tendsto (fun t : ℝ≥0 ↦ (t : ℝ)) (𝓝[>] 0) (𝓝 0) :=
    NNReal.continuous_coe.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have err : Tendsto (fun t : ℝ≥0 ↦ L - varianceProfile p t / (t : ℝ)) (𝓝[>] 0) (𝓝 0) := by
    apply squeeze_zero' (g := fun t : ℝ≥0 ↦ (t : ℝ) * (2 * L ^ 2)) _ _
      (by simpa using T.mul_const (2 * L ^ 2))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have pos : 0 < (t : ℝ) := ht
      exact sub_nonneg.mpr ((div_le_iff₀ pos).mpr (by
        have h := (varianceProfile_linear_error p hp t).1
        change 0 ≤ (t : ℝ) * L - _ at h; linarith))
    · filter_upwards [self_mem_nhdsWithin] with t ht
      have pos : 0 < (t : ℝ) := ht
      have h := (varianceProfile_linear_error p hp t).2
      change (t : ℝ) * L - _ ≤ 2 * ((t : ℝ) * L) ^ 2 at h
      rw [sub_le_iff_le_add, ← sub_le_iff_le_add', le_div_iff₀ pos]; nlinarith
  simpa only [sub_sub_cancel, sub_zero] using (tendsto_const_nhds (x := L)).sub err

end ProbabilityTheory.PoissonUrn
