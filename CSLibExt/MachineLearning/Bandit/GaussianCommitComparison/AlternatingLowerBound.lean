/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Bandit.GaussianCommitComparison.AlternatingExperiment
public import MathlibExt.InformationTheory.BretagnolleHuber
public import MathlibExt.InformationTheory.ScalarGaussianKL
public import Mathlib.Analysis.Asymptotics.Lemmas
public import Mathlib.Topology.Order.LiminfLimsup

/-!
# Regret lower bound for alternating explore-then-commit strategies

Source: A. Garivier, T. Lattimore and E. Kaufmann,
[*On Explore-Then-Commit Strategies*](https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf),
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §3, Theorem 4 (p. 5).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Finset Filter Asymptotics
open scoped ENNReal NNReal Topology

namespace Cslib.MachineLearning.Bandit.GaussianCommitComparison

private abbrev countAt (T : ℕ) (i : Fin 2) (ω : Trajectory 2) := pullCount i (Trajectory.prefix T ω)

private theorem count_int (P : Measure (Trajectory 2)) [IsFiniteMeasure P] (T : ℕ) (i : Fin 2) :
    Integrable (fun ω ↦ (countAt T i ω : ℝ)) P :=
  (integrable_const (T : ℝ)).mono'
    (((measurable_of_countable Nat.cast).comp ((measurable_pullCount i).comp
      (Trajectory.measurable_prefix T))).aestronglyMeasurable)
    (ae_of_all _ fun ω ↦ by simpa using pullCount_le i (Trajectory.prefix T ω))

private theorem count_real (P : Measure (Trajectory 2)) [IsFiniteMeasure P] (T : ℕ) (i : Fin 2) :
    (∫⁻ ω, (countAt T i ω : ℝ≥0∞) ∂P) = ENNReal.ofReal (∫ ω, (countAt T i ω : ℝ) ∂P) := by
  rw [ofReal_integral_eq_lintegral_ofReal (count_int P T i) (ae_of_all _ fun ω ↦ Nat.cast_nonneg _)]
  simp

private theorem envRegret (μ : Fin 2 → ℝ) (p : Policy 2) (T : ℕ) {a i : Fin 2}
    (h : μ i < μ a) : regret (gaussianArms μ) p T =
      (μ a - μ i) * ∫ ω, (countAt T i ω : ℝ) ∂trajectoryLaw (gaussianArms μ) p := by
  have hg (j) : (gaussianArms μ).mean j = μ j := integral_id_gaussianReal
  have hfin : (gaussianArms μ).HasFiniteMeans := fun _ ↦ memLp_one_iff_integrable.mp
    (memLp_id_gaussianReal 1)
  have hne : a ≠ i := by rintro rfl; exact h.false
  have hj (j : Fin 2) : j = a ∨ j = i := by fin_cases a <;> fin_cases i <;> fin_cases j <;> simp_all
  have hm : (gaussianArms μ).maxMean = μ a := by
    refine (sup'_le _ _ (fun j _ ↦ ?_)).antisymm ((hg a).symm ▸ (gaussianArms μ).mean_le_maxMean a)
    rcases hj j with rfl | rfl
    · rw [hg]
    · simpa only [hg] using h.le
  have hh := integral_map (μ := trajectoryLaw (gaussianArms μ) p)
    (Trajectory.measurable_prefix T).aemeasurable
    (f := fun H : History 2 T ↦ (pullCount i H : ℝ))
    (((measurable_of_countable Nat.cast).comp (measurable_pullCount i)).aestronglyMeasurable)
  rw [map_prefix_trajectoryLaw] at hh
  rw [regret_eq_sum_sub_mul_integral_pullCount _ _ hfin, hm, sum_eq_single i, hg, hh]
  · intro j _ hji; rw [(hj j).resolve_right hji, hg, sub_self, zero_mul]
  · simp

/- A binary information upper bound controls the two error probabilities, including endpoints. -/
private theorem exp_le_errors {p q : unitInterval} {D : ℝ} (hD : 0 ≤ D)
    (he : MathlibExt.InformationTheory.binaryRelativeEntropy p q ≤ ENNReal.ofReal D) :
    2⁻¹ * Real.exp (-D) ≤ (p:ℝ) + (1-(q:ℝ)) := by
  let P := bernoulliMeasure true false p
  let Q := bernoulliMeasure true false q
  change klDiv P Q ≤ ENNReal.ofReal D at he
  have hf : klDiv P Q ≠ ⊤ := ne_top_of_le_ne_top ENNReal.ofReal_ne_top he
  have bh := inv_two_mul_exp_neg_klDiv_le_measure_add_measure_compl P Q
    (A := {true}) (measurableSet_singleton true)
  rw [← EReal.coe_ennreal_toReal hf, ← EReal.coe_neg, EReal.exp_coe] at bh
  have hr := ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, measure_ne_top _ _⟩) bh
  rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.exp_pos _).le, ENNReal.toReal_inv,
    ENNReal.toReal_ofNat, ENNReal.toReal_add (measure_ne_top _ _) (measure_ne_top _ _)] at hr
  change 2⁻¹ * Real.exp (-(klDiv P Q).toReal) ≤ P.real {true} + Q.real {true}ᶜ at hr
  have h1 : P.real {true} = (p:ℝ) := by simp [P]
  have h2 : Q.real {true}ᶜ = 1 - (q:ℝ) := by simp [Q]
  rw [h1, h2] at hr
  refine le_trans ?_ hr
  gcongr
  exact ENNReal.toReal_le_of_le_ofReal hD he

private theorem cost_errors {T : ℕ} (x : AlternatingExperiment T) (μ alt : Fin 2 → ℝ)
    (i : Fin 2) (c : ℝ) (hc : 0 ≤ c)
    (hkl : ∀ j, klDiv ((gaussianArms μ).law j) ((gaussianArms alt).law j) = ENNReal.ofReal c) :
    2⁻¹ * Real.exp (-((∫ ω, (countAt T i ω : ℝ)
        ∂trajectoryLaw (gaussianArms μ) x.policy) * (2*c))) ≤
      (trajectoryLaw (gaussianArms μ) x.policy).real (x.earlyCommit i) +
        (trajectoryLaw (gaussianArms alt) x.policy).real (x.earlyCommit i)ᶜ := by
  let P := trajectoryLaw (gaussianArms μ) x.policy
  let Q := trajectoryLaw (gaussianArms alt) x.policy
  let E := x.earlyCommit i
  let z := ∫ ω, (countAt T i ω : ℝ) ∂P
  have hz : 0 ≤ z := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have bound := binaryRelativeEntropy_le_stoppedPullCount_of_bounded (gaussianArms μ)
    (gaussianArms alt) x.policy x.isStopping_capStop (n := 2*(T/4))
    (fun _ ↦ min_le_right _ _) (x.measurable_earlyCommit i)
  have hj (j : Fin 2) : (∫⁻ ω, stoppedPullCount x.capStop j ω ∂P) ≤ ENNReal.ofReal z := by
    rw [← count_real P T i]
    exact lintegral_mono_ae (x.stoppedPullCount_cap_le μ i j)
  have h : MathlibExt.InformationTheory.binaryRelativeEntropy
      ⟨P.real E, by simp⟩ ⟨Q.real E, by simp⟩ ≤ ENNReal.ofReal (z * (2*c)) := by
    refine bound.trans ?_
    simp_rw [hkl]
    calc
      _ ≤ ∑ _j : Fin 2, ENNReal.ofReal z * ENNReal.ofReal c :=
        sum_le_sum fun j _ ↦ mul_le_mul_left (hj j) _
      _ = ENNReal.ofReal (z*(2*c)) := by
        rw [Fin.sum_univ_two, ← ENNReal.ofReal_mul hz, ← ENNReal.ofReal_add
          (mul_nonneg hz hc) (mul_nonneg hz hc)]; congr 1; ring
  have hme := x.isStopping_capStop.measurableSpace_le _ (x.measurable_earlyCommit i)
  have hcomp : Q.real Eᶜ = 1 - Q.real E := probReal_compl_eq_one_sub hme
  change _ ≤ P.real E + Q.real Eᶜ
  rw [hcomp]; exact exp_le_errors (mul_nonneg hz (mul_nonneg zero_le_two hc)) h

private theorem markov_ae (P : Measure (Trajectory 2)) [IsProbabilityMeasure P]
    (T : ℕ) (i : Fin 2) (E : Set (Trajectory 2))
    (h : ∀ᵐ ω ∂P, ω ∈ E → T / 4 ≤ countAt T i ω) :
    ((T / 4 : ℕ) : ℝ) * P.real E ≤ ∫ ω, (countAt T i ω : ℝ) ∂P := by
  have h' : E ≤ᵐ[P] {ω | (T/4 : ℕ) ≤ countAt T i ω} := h
  have hM := measure_mono_ae h'
  have hR := ENNReal.toReal_mono (measure_ne_top _ _) hM
  refine (mul_le_mul_of_nonneg_left hR (Nat.cast_nonneg _)).trans ?_
  have hge := mul_meas_ge_le_integral_of_nonneg (ae_of_all P fun ω ↦
    Nat.cast_nonneg (countAt T i ω) (α := ℝ)) (count_int P T i) ((T/4 : ℕ):ℝ)
  simpa only [Nat.cast_le, measureReal_def] using hge

/- Midpoint alternatives move both means by the same magnitude and reverse the winner. -/
private theorem testing_lower {T : ℕ} (x : AlternatingExperiment T) (μ : Fin 2 → ℝ) {a i : Fin 2}
    (hgap : μ i < μ a) {η : ℝ} (hη : 0 < η) (hT : 8 ≤ T) :
    let d := (μ a-μ i+η)/2
    let alt := fun j ↦ if j=i then μ j + d else μ j - d
    (T:ℝ) / 16 * min (μ a-μ i) η *
      Real.exp (-(regret (gaussianArms μ) x.policy T * (d^2/(μ a-μ i)))) ≤
      regret (gaussianArms μ) x.policy T + regret (gaussianArms alt) x.policy T := by
  classical
  dsimp only
  let Δ := μ a - μ i
  let d := (Δ+η)/2
  let alt := fun j ↦ if j=i then μ j + d else μ j - d
  let P := trajectoryLaw (gaussianArms μ) x.policy
  let Q := trajectoryLaw (gaussianArms alt) x.policy
  let E := x.earlyCommit i
  let z := ∫ ω, (countAt T i ω : ℝ) ∂P
  let w := ∫ ω, (countAt T a ω : ℝ) ∂Q
  have hΔ : 0 < Δ := sub_pos.mpr hgap
  have hai : a ≠ i := by rintro rfl; exact hgap.false
  have halt : alt i - alt a = η := by simp [alt, hai, d, Δ]; ring
  have hkl (j : Fin 2) : klDiv ((gaussianArms μ).law j) ((gaussianArms alt).law j) =
      ENNReal.ofReal (d^2/2) := by
    change klDiv (gaussianReal (μ j) 1) (gaussianReal (alt j) 1) = _
    rw [MathlibExt.InformationTheory.ScalarGaussianKL.klDiv_gaussianReal_same_variance
      _ _ _ one_pos, NNReal.coe_one, mul_one]
    congr 1; dsimp only [alt]; split_ifs <;> ring
  have htest := cost_errors x μ alt i (d^2/2) (by positivity) hkl
  change 2⁻¹ * Real.exp (-(z*(2*(d^2/2)))) ≤ P.real E + Q.real Eᶜ at htest
  have hE := markov_ae P T i E (x.le_total_of_early μ i)
  have hEc := markov_ae Q T a Eᶜ (x.le_total_of_not_early alt hai)
  have hR : regret (gaussianArms μ) x.policy T = Δ*z := envRegret _ _ _ hgap
  have hR' : regret (gaussianArms alt) x.policy T = η*w := by
    rw [envRegret alt x.policy T (a := i) (i := a) (by linarith [halt]), halt]
  have htr : (T:ℝ)/8 ≤ ((T/4:ℕ):ℝ) := by
    rw [div_le_iff₀ (by norm_num)]; exact_mod_cast (show T ≤ T/4*8 by omega)
  have hE' := (mul_le_mul_of_nonneg_right htr (measureReal_nonneg (μ := P) (s := E))).trans hE
  have hEc' := (mul_le_mul_of_nonneg_right htr (measureReal_nonneg (μ := Q) (s := Eᶜ))).trans hEc
  let m := min Δ η
  have hm : 0 ≤ m := le_min hΔ.le hη.le
  have hz : 0 ≤ z := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  have hw : 0 ≤ w := integral_nonneg fun _ ↦ Nat.cast_nonneg _
  change T/16 * m * Real.exp (-(regret (gaussianArms μ) x.policy T*(d^2/Δ))) ≤
    regret (gaussianArms μ) x.policy T + regret (gaussianArms alt) x.policy T
  rw [hR, hR', show Δ*z*(d^2/Δ)=z*(2*(d^2/2)) by field_simp [hΔ.ne']]
  calc
    _ = m * ((T:ℝ)/8) * (2⁻¹ * Real.exp (-(z*(2*(d^2/2))))) := by ring
    _ ≤ m * ((T:ℝ)/8) * (P.real E + Q.real Eᶜ) :=
      mul_le_mul_of_nonneg_left htest (mul_nonneg hm (by positivity))
    _ = m * (((T:ℝ)/8)*P.real E) + m * (((T:ℝ)/8)*Q.real Eᶜ) := by ring
    _ ≤ m*z + m*w := add_le_add (mul_le_mul_of_nonneg_left hE' hm)
      (mul_le_mul_of_nonneg_left hEc' hm)
    _ ≤ Δ*z + η*w := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) hz)
      (mul_le_mul_of_nonneg_right (min_le_right _ _) hw)

/-- **Uniform efficiency of an alternating-commit family.** Let $X=(X_T)_{T\in\mathbb N}$ assign
to each horizon $T$ an alternating explore-then-commit experiment with horizon $T$: a two-arm
policy, an exploration stopping time $\tau$ of the observed arm–reward pairs with values in
$\mathbb N\cup\{\infty\}$ and even finite values, and a commitment arm $\hat a$ measurable at
$\tau$, such that for every vector of unit-variance Gaussian means, almost surely, each round
$j\in\{0,\dots,T-1\}$ (counted from zero) pulls arm $0$ if $j<\tau$ and $j$ is even, arm $1$
if $j<\tau$ and $j$ is odd, and arm $\hat a$ if $j\ge\tau$. For a vector
of means $\mu=(\mu_0,\mu_1)\in\mathbb R^2$, let $R_\mu(T)$ be the expected regret of the policy of
$X_T$ over rounds $0,\dots,T-1$ when arm $i$ has reward law $\mathcal N(\mu_i,1)$:
$T\max(\mu_0,\mu_1)$ minus the expected sum of the rewards of those rounds. The family is
uniformly efficient if $R_\mu(T)=o(T^p)$ as $T\to\infty$ through the natural numbers, for every
$\mu\in\mathbb R^2$, equal means included, and every real $p>0$.

Source: A. Garivier, T. Lattimore and E. Kaufmann,
[*On Explore-Then-Commit Strategies*](https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf),
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §§1–2 (pp. 1–3):
uniform efficiency in §2, equation (3), is stated for one strategy with $S=H=\mathbb R^2$, using
regret $R_\mu^\pi(T)$ as in §1, equation (1), which sums the means of the pulled arms in place of
the rewards. The source allows the ETC stopping time to depend on the horizon $T$; this dependence
is represented by the family $X$ here. -/
def UniformlyEfficient (X : ∀ T, AlternatingExperiment T) : Prop :=
  ∀ (μ : Fin 2 → ℝ) (p : ℝ), 0 < p →
    (fun T ↦ regret (gaussianArms μ) (X T).policy T) =o[atTop] fun T ↦ (T:ℝ)^p

private theorem eventually_count_log {r r' : ℕ → ℝ} {m d c : ℝ} (hm : 0 < m) (hd : 0 < d)
    (hkey : ∀ T : ℕ, 8 ≤ T → (T:ℝ)/16 * m * Real.exp (-(r T*d)) ≤ r T + r' T)
    (hsmall : ∀ p : ℝ, 0 < p → (fun T ↦ r T + r' T) =o[atTop] fun T ↦ (T:ℝ)^p)
    (hcd : c*d < 1) : ∀ᶠ T : ℕ in atTop, c*Real.log T ≤ r T := by
  let p := (1-c*d)/2
  have hp : 0 < p := by dsimp [p]; linarith
  have hg : Tendsto (fun T : ℕ ↦ p * Real.log T) atTop atTop :=
    (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop hp
  filter_upwards [(hsmall p hp).bound one_pos, hg.eventually_ge_atTop (Real.log (16/m)),
    eventually_ge_atTop 8] with T hr hlog hT
  have hpos : (0:ℝ) < T := by exact_mod_cast (show 0 < T by omega)
  have hsum : r T + r' T ≤ (T:ℝ)^p := by
    rw [one_mul, Real.norm_of_nonneg (Real.rpow_nonneg hpos.le _), Real.norm_eq_abs] at hr
    exact (le_abs_self _).trans hr
  have h := Real.log_le_log (by positivity : (0:ℝ) < (T:ℝ)/16 * m * Real.exp (-(r T*d)))
    ((hkey T hT).trans hsum)
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp,
    Real.log_mul (by positivity) hm.ne', Real.log_div hpos.ne' (by norm_num),
    Real.log_rpow hpos] at h
  rw [Real.log_div (by norm_num) hm.ne'] at hlog
  have heq : 2*(p*Real.log T) = Real.log T - (c*d)*Real.log T := by dsimp [p]; ring
  apply le_of_mul_le_mul_right _ hd
  linarith [show (c*Real.log T)*d=(c*d)*Real.log T by ring]

private theorem oriented_lower (X : ∀ T, AlternatingExperiment T) (hX : UniformlyEfficient X)
    (μ : Fin 2 → ℝ) {a i : Fin 2} (hi : μ i < μ a) :
    ENNReal.ofReal (4/(μ a-μ i)) ≤ liminf
      (fun T ↦ ENNReal.ofReal (regret (gaussianArms μ) (X T).policy T / Real.log T)) atTop := by
  let Δ := μ a - μ i
  have hΔ : 0 < Δ := sub_pos.mpr hi
  let R := fun T ↦ regret (gaussianArms μ) (X T).policy T
  let L := liminf (fun T ↦ ENNReal.ofReal (R T / Real.log T)) atTop
  change ENNReal.ofReal (4/Δ) ≤ L
  by_contra! h
  obtain ⟨y, hLy, hy⟩ := exists_between h
  have hyf : y ≠ ⊤ := ne_top_of_lt hy
  let c := y.toReal
  have hc : c < 4/Δ := by
    have hy' := (ENNReal.toReal_lt_toReal hyf ENNReal.ofReal_ne_top).mpr hy
    simpa [c, ENNReal.toReal_ofReal (show 0 ≤ 4/Δ by positivity)] using hy'
  have hc0 : c*((Δ/2)^2/Δ) < 1 := by
    have h := (lt_div_iff₀ hΔ).mp hc
    rw [show (Δ/2)^2/Δ = Δ/4 by field_simp [hΔ.ne']; ring]; linarith
  have hcont : ContinuousAt (fun η : ℝ ↦ c * (((Δ + η)/2)^2/Δ)) 0 := by fun_prop
  have hev : ∀ᶠ η : ℝ in 𝓝[>] 0, c*(((Δ+η)/2)^2/Δ) < 1 :=
    hcont.continuousWithinAt.tendsto.eventually_lt_const (by simpa using hc0)
  have hpos : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η, hη, hcd⟩ := (hpos.and hev).exists
  let d := (Δ+η)/2
  let alt := fun j ↦ if j=i then μ j + d else μ j - d
  let R' := fun T ↦ regret (gaussianArms alt) (X T).policy T
  have hd : 0 < d := div_pos (add_pos hΔ hη) (by norm_num)
  have hsum (p : ℝ) (hp : 0 < p) : (fun T ↦ R T + R' T) =o[atTop] fun T ↦ (T:ℝ)^p :=
    (hX μ p hp).add (hX alt p hp)
  have he := eventually_count_log (r := R) (r' := R') (lt_min hΔ hη)
    (div_pos (sq_pos_of_pos hd) hΔ) (fun T hT ↦ testing_lower (X T) μ hi hη hT) hsum hcd
  apply hLy.not_ge
  apply le_liminf_of_le (by isBoundedDefault)
  filter_upwards [he, eventually_ge_atTop 2] with T hT hT2
  have hl : 0 < Real.log (T:ℝ) := Real.log_pos (by exact_mod_cast (show 1 < T by omega))
  exact (ENNReal.ofReal_toReal hyf) ▸ ENNReal.ofReal_le_ofReal ((le_div_iff₀ hl).mpr hT)

/-- **Leading regret floor for alternating explore-then-commit.** Let $X=(X_T)_{T\in\mathbb N}$
assign to each horizon $T$ an alternating explore-then-commit experiment with horizon $T$: a
two-arm policy, an exploration stopping time $\tau$ of the observed arm–reward pairs whose finite
values are even, and a commitment arm $\hat a$ measurable at $\tau$, such that for every vector
of unit-variance Gaussian means, almost surely, each round $j\in\{0,\dots,T-1\}$ (rounds counted
from zero) pulls arm $0$ if $j<\tau$ and $j$ is even, arm $1$ if $j<\tau$ and $j$ is odd, and
arm $\hat a$ if $j\ge\tau$. Assume $X$ is uniformly efficient: for every
$\mu=(\mu_0,\mu_1)\in\mathbb R^2$ and every real $p>0$, the expected regret $R_\mu(T)$ of the
policy of $X_T$ over rounds $0,\dots,T-1$, when arm $i$ has reward law $\mathcal N(\mu_i,1)$, is
$o(T^p)$. Then for every $\mu\in\mathbb R^2$ with $\mu_0\ne\mu_1$, writing
$\Delta=|\mu_0-\mu_1|$,

$$\liminf_{T\to\infty}\frac{R_\mu(T)}{\log T}\ge\frac4\Delta,$$

where $T$ runs through the natural numbers, the lower limit is taken in $[0,\infty]$ (a negative
ratio would count as $0$) and may be $\infty$, and for $T\in\{0,1\}$ the ratio is $0$ by the
conventions $\log0=0$ and $x/0=0$.

Source: A. Garivier, T. Lattimore and E. Kaufmann,
[*On Explore-Then-Commit Strategies*](https://proceedings.neurips.cc/paper_files/paper/2016/file/ef575e8837d065a1683c022d2077d342-Paper.pdf),
Advances in Neural Information Processing Systems 29 (NeurIPS 2016), §3, Theorem 4 (p. 5), for
an ETC strategy uniformly efficient on $H=\mathbb R^2$, with time steps $t=1,\dots,T$ and arms $1$
and $2$. The paper presents the strategy as a stopping time and decision on the rewards-only
filtration (§2, pp. 1–3); the class here uses an explicit policy on arm–reward histories and
requires it to follow the rule almost surely under each Gaussian instance during the first $T$
rounds. The case $\mu_0=\mu_1$ is not covered here. -/
theorem le_liminf_regret_alternatingCommit_div_log (X : ∀ T, AlternatingExperiment T)
    (hX : UniformlyEfficient X) (μ : Fin 2 → ℝ) (hgap : μ 0 ≠ μ 1) :
    ENNReal.ofReal (4/|μ 0-μ 1|) ≤ liminf
      (fun T ↦ ENNReal.ofReal (regret (gaussianArms μ) (X T).policy T / Real.log T)) atTop := by
  rcases lt_or_gt_of_ne hgap with h | h
  · simpa only [abs_of_neg (sub_neg.mpr h), neg_sub] using oriented_lower X hX μ h
  · simpa only [abs_of_pos (sub_pos.mpr h)] using oriented_lower X hX μ h

end Cslib.MachineLearning.Bandit.GaussianCommitComparison
