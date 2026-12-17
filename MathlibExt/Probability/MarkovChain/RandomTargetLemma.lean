/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import MathlibExt.Probability.FiniteMarkovChainConstruction
public import Mathlib.Probability.Process.HittingTime
import MathlibExt.Probability.ErgodicMarkovChain
import MathlibExt.Probability.MarkovChain.AbsorptionProbability
import MathlibExt.Probability.MarkovChainFunctionCK
import MathlibExt.Probability.Statistics.WaldInequalities
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# The random target lemma

The target is sampled from the stationary distribution. A visit at time zero counts, so the mean
hitting time on the diagonal is zero. We work with the canonical law on paths and identify the
expectation using a potential whose drift is $-1$ until the target is reached. Stationarity then
makes the average of the potentials harmonic, even for a periodic chain.
-/

public section

open MeasureTheory ProbabilityTheory Filter Matrix
open scoped ENNReal Topology
open MathlibExt.Probability.MarkovChainConstruction
open MathlibExt.Probability.FiniteMarkovChain
open MathlibExt.Probability.MarkovChainFunctionCK

namespace StochasticMatrix

variable {M : ℕ}
local notation "S" => Fin (M + 1)
local notation "Ω" => ℕ → S
local notation "X" => (fun (n : ℕ) (ω : Ω) ↦ ω n)
local notation "ℙ[" P ", " x "]" => markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
local notation "τ[" y "]" => hittingAfter X ({y} : Set S) 0
local notation "H[" P ", " x ", " y "]" => ∫⁻ ω, ENat.toENNReal (τ[y] ω) ∂ℙ[P, x]

private lemma reaches (P : StochasticMatrix M) (hirr : P.IsIrreducible) (y : S) :
    ∀ x ∉ ({y} : Set S), ∃ n, ∃ z ∈ ({y} : Set S), 0 < (P.toMatrix ^ n) x z := by
  intro x _
  obtain ⟨n, -, hn⟩ := hirr x y
  exact ⟨n, y, rfl, by rwa [← P.matPow_eq_pow]⟩

-- Solve the finite boundary value problem: f vanishes at y and loses one in mean at every
-- other state. The homogeneous system has trivial kernel by the maximum principle.
private lemma potential (P : StochasticMatrix M) (hirr : P.IsIrreducible) (y : S) :
    ∃ f : S → ℝ, f y = 0 ∧ (∀ x, 0 ≤ f x) ∧ ∀ x ≠ y, f x = 1 + ∑ z, P.prob x z * f z := by
  classical
  have hrow : P.toMatrix ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  let B : Matrix S S ℝ := fun x z ↦ if x = y then 0 else P.prob x z
  let L := ((1 : Matrix S S ℝ) - B).mulVecLin
  have applyL (f : S → ℝ) (x : S) : L f x = f x - if x = y then 0 else ∑ z, P.prob x z * f z := by
    simp only [L, mulVecLin_apply, sub_mulVec, one_mulVec, Pi.sub_apply]
    by_cases h : x = y <;> simp [B, Matrix.mulVec, dotProduct, h]
  have hk : L.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro f hf
    have hz (x) := congrFun hf x
    simp only [applyL, Pi.zero_apply, sub_eq_zero] at hz
    funext x
    apply Matrix.eq_of_harmonic hrow (reaches P hirr y) (f := f) (g := 0)
    · intro z hz'
      have hzy : z ≠ y := hz'
      simpa [hzy, toMatrix] using hz z
    · simp
    · rintro z rfl; simpa using hz z
  obtain ⟨f, hf⟩ := (LinearMap.injective_iff_surjective.mp (LinearMap.ker_eq_bot.mp hk))
    (fun x : S ↦ if x = y then (0 : ℝ) else 1)
  have he (x) := congrFun hf x
  simp only [applyL] at he
  have hy : f y = 0 := by simpa using he y
  have hoff (x) (hx : x ≠ y) : f x = 1 + ∑ z, P.prob x z * f z := by
    specialize he x; simp [hx] at he; linarith
  refine ⟨f, hy, fun x ↦ neg_nonpos.mp ?_, hoff⟩
  apply Matrix.nonpos_of_subharmonic hrow (reaches P hirr y) (d := fun z ↦ -f z)
  · intro z hz
    simp only [mul_neg, Finset.sum_neg_distrib, neg_le_neg_iff]
    change (∑ w, P.prob z w * f w) ≤ f z
    linarith [hoff z hz]
  · rintro z rfl; simp [hy]

/-- **Integrating one finite transition row.** The expectation of a real observable
under the finite-chain kernel at $x$ equals the sum of its values weighted by $P(x,z)$.

Source: one-step expectation used in Aldous and Fill, *Reversible Markov Chains and Random
Walks on Graphs*, 2014 recompilation,
[§3.1.1, (3.8), p. 61](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=61);
this is the finite-atom integral formula. -/
public theorem integral_finiteChainKernel (P : StochasticMatrix M) (f : S → ℝ) (x : S) :
    ∫ z, f z ∂finiteChainKernel P x = ∑ z, P.prob x z * f z := by
  rw [integral_fintype Integrable.of_finite]
  refine Finset.sum_congr rfl fun z _ ↦ ?_
  have hz := finiteChainKernel_apply P x {z}
  simp only [Finset.coe_singleton, Finset.sum_singleton] at hz
  simp [Measure.real_def, hz, ENNReal.toReal_ofReal (P.nonneg x z)]

-- Stop accounting for the potential on first reaching y. At horizon n its expected remaining
-- value plus the first n survival probabilities is exactly its initial value.
private lemma hitting_mean (P : StochasticMatrix M) (x y : S) {f : S → ℝ} (hy : f y = 0)
    (hf : ∀ z, 0 ≤ f z) (hoff : ∀ z ≠ y, f z = 1 + ∑ w, P.prob z w * f w) :
    (∫⁻ ω, ENat.toENNReal (τ[y] ω) ∂ℙ[P, x]) = ENNReal.ofReal (f x) := by
  classical
  let μ := ℙ[P, x]
  let A (n : ℕ) : Set Ω := {ω | (n : WithTop ℕ) < τ[y] ω}
  have avoid (n : ℕ) (ω : Ω) : ω ∈ A n ↔ ∀ j ≤ n, ω j ≠ y := by
    change (n : WithTop ℕ) < τ[y] ω ↔ _
    have he := hittingAfter_le_iff (u := X) (s := {y}) (n := 0) (i := n) (ω := ω)
    exact (not_le.symm.trans (not_congr he)).trans (by simp)
  let r (n : ℕ) := ∫ ω in A n, f (ω n) ∂μ
  let q (n : ℕ) := μ.real (A n)
  have hMC := isFiniteMarkovChain_markovChainMeasure P x
  have hs : IsStoppingTime Filtration.piLE (τ[y]) :=
    Adapted.isStoppingTime_hittingAfter hMC.adapted (measurableSet_singleton _)
  have hA (n : ℕ) : MeasurableSet[Filtration.piLE n] (A n) := by
    rw [show A n = {ω | τ[y] ω ≤ (n : WithTop ℕ)}ᶜ by ext; simp [A]]
    exact (hs n).compl
  have hm (n : ℕ) : MeasurableSet (A n) := (Filtration.piLE.le n) _ (hA n)
  let C := ∑ z, f z
  have hC (z : S) : ‖f z‖ ≤ C := by
    rw [Real.norm_eq_abs, abs_of_nonneg (hf z)]
    exact Finset.single_le_sum (fun i _ ↦ hf i) (by simp)
  have hint (n : ℕ) : Integrable (fun ω : Ω ↦ f (ω n)) μ :=
    Integrable.of_bound ((measurable_of_finite f).comp (measurable_pi_apply n)).aestronglyMeasurable
      C (Eventually.of_forall fun _ ↦ hC _)
  have r0 : r 0 = f x := by
    dsimp only [r]
    rw [← integral_indicator (hm 0)]
    convert integral_const (μ := μ) (f x) using 1
    · apply integral_congr_ae
      filter_upwards [ae_eval_zero_markovChainMeasure P x] with ω hω
      by_cases hx : x = y
      · subst y; simp [Set.indicator_apply, hω, hy]
      · have hmem : ω ∈ A 0 := by
          apply (avoid 0 ω).2
          simpa [hω] using hx
        simp [hmem, hω]
    · simp
  have step (n) : r (n + 1) = r n - q n := by
    have hkeep : r (n + 1) = ∫ ω in A n, f (ω (n + 1)) ∂μ := by
      dsimp only [r]
      rw [← integral_indicator (hm _), ← integral_indicator (hm _)]
      apply integral_congr_ae; filter_upwards with ω
      by_cases h : ω (n + 1) = y
      · simp [Set.indicator_apply, h, hy]
      · have he : ω ∈ A (n + 1) ↔ ω ∈ A n := by
          rw [avoid, avoid]
          constructor
          · exact fun hn j hj ↦ hn j (by omega)
          · intro hn j hj
            obtain hj | rfl := Nat.lt_or_eq_of_le hj
            · exact hn j (by omega)
            · exact h
        simp only [Set.indicator_apply, he]
    rw [hkeep, ← setIntegral_condExp (Filtration.piLE.le n) (hint _) (hA n)]
    have hcond := IsMarkovChain.condExp_one_step_eq_integral hMC.toIsMarkovChain n
      (measurable_of_finite f).stronglyMeasurable ⟨C, hC⟩
    rw [show r n - q n = ∫ ω in A n, (f (ω n) - 1) ∂μ by
      rw [integral_sub (hint n).integrableOn (integrable_const 1).integrableOn, setIntegral_const]
      simp [q, r]]
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae hcond, ae_restrict_mem (hm n)] with ω hω hmem
    have hz : ω n ≠ y := notMem_of_lt_hittingAfter hmem (Nat.zero_le n)
    change _ = f (ω n) - 1
    rw [show μ[(fun ω : Ω ↦ f (ω (n + 1))) | Filtration.piLE n] ω = _ from hω,
      integral_finiteChainKernel]
    linarith [hoff _ hz]
  have htel (n) : (∑ i ∈ Finset.range n, q i) + r n = f x := by
    induction n with
    | zero => simpa using r0
    | succ n ih => rw [Finset.sum_range_succ, step]; linarith
  have hr (n) : 0 ≤ r n := integral_nonneg fun _ ↦ hf _
  have hsum : Summable q := summable_of_sum_range_le (fun _ ↦ ENNReal.toReal_nonneg)
    (fun n ↦ by linarith [htel n, hr n])
  have hlim : Tendsto r atTop (𝓝 0) := by
    apply squeeze_zero hr (fun n ↦ ?_) (by simpa using hsum.tendsto_atTop_zero.const_mul C)
    exact (le_abs_self _).trans
      (norm_setIntegral_le_of_norm_le_const (measure_lt_top μ _) (fun _ _ ↦ hC _))
  have hval := tendsto_nhds_unique ((hsum.tendsto_sum_tsum_nat.add hlim).congr (fun n ↦ htel n))
    tendsto_const_nhds
  rw [lintegral_enat_eq_tsum (T := τ[y]) μ hm]
  calc
    _ = ∑' n, ENNReal.ofReal (q n) := tsum_congr fun n ↦
      (ofReal_measureReal (μ := μ) (s := A n) (measure_ne_top _ _)).symm
    _ = _ := by
      rw [← ENNReal.ofReal_tsum_of_nonneg (f := q) (fun _ ↦ ENNReal.toReal_nonneg) hsum]
      exact congrArg ENNReal.ofReal (by simpa using hval)

-- The stationary average of the one-step loss of any potential is zero.
private lemma stationary_drift (P : StochasticMatrix M) (π : Distribution M)
    (hπ : P.IsStationary π) (f : S → ℝ) :
    ∑ x, π.val x * (f x - ∑ z, P.prob x z * f z) = 0 := by
  simp_rw [mul_sub, Finset.mul_sum, ← mul_assoc]
  rw [Finset.sum_sub_distrib, Finset.sum_comm (f := fun x z ↦ π.val x * P.prob x z * f z)]
  simp_rw [← Finset.sum_mul]
  exact sub_eq_zero.mpr (Finset.sum_congr rfl fun z _ ↦ congrArg (· * f z) (hπ z).symm)

/-- **Random target lemma.** Let $P$ be an irreducible Markov chain on a nonempty finite state
space with stationary distribution $\pi$. Write $\tau_y=\min\{t\ge0:X_t=y\}$ for the first visit
to $y$, counting the starting state. Then the target time $\sum_y\pi(y)\mathbb E_a[\tau_y]$ is
the same for any two starting states $a$ and $b$.

Source: D. A. Levin and Y. Peres, with contributions by E. L. Wilmer, *Markov Chains and Mixing Times*,
2nd ed., [§10.2, equation (10.2) and Lemma 10.1, p. 129](https://pages.uoregon.edu/dlevin/MARKOV/mcmt2e.pdf#page=145).
The hitting-time convention is given in §1.5.2, p. 10. -/
public theorem random_target_lemma (P : StochasticMatrix M) (hirr : P.IsIrreducible)
    (π : Distribution M) (hπ : P.IsStationary π) (a b : S) :
    ∑ y, ENNReal.ofReal (π.val y) * H[P, a, y] = ∑ y, ENNReal.ofReal (π.val y) * H[P, b, y] := by
  classical
  have hrow : P.toMatrix ∈ rowStochastic ℝ S := mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  choose f hf0 hfnonneg hf using potential P hirr
  have hm (x y : S) : H[P, x, y] = ENNReal.ofReal (f y x) :=
    hitting_mean P x y (hf0 y) (hfnonneg y) (hf y)
  have hsum (x : S) : ∑ y, ENNReal.ofReal (π.val y) * H[P, x, y] =
      ENNReal.ofReal (∑ y, π.val y * f y x) := by
    simp_rw [hm, ← ENNReal.ofReal_mul (π.nonneg _)]
    exact (ENNReal.ofReal_sum_of_nonneg fun y _ ↦ mul_nonneg (π.nonneg y) (hfnonneg y x)).symm
  rw [hsum, hsum]
  apply congrArg ENNReal.ofReal
  let D (y x : S) := f y x - ∑ z, P.prob x z * f y z
  let c (y : S) := 1 - D y y
  have hD (y x : S) : D y x = 1 - (if x = y then c y else 0) := by
    by_cases h : x = y
    · subst x; simp [c]
    · simp only [h, ite_false, sub_zero, D]
      linarith [hf y x h]
  -- The off-diagonal loss is one. Stationarity forces its correction at the target.
  have norm (y : S) : π.val y * c y = 1 := by
    have he : ∑ x, π.val x * D y x = 0 := stationary_drift P π hπ _
    simp_rw [hD, mul_sub, mul_one, mul_ite, mul_zero] at he
    simp [Finset.sum_sub_distrib, π.sum_one] at he
    linarith
  let v (x : S) := ∑ y, π.val y * f y x
  have hv (x : S) : v x = ∑ z, P.prob x z * v z := by
    have hd : ∑ y, π.val y * D y x = 0 := by
      simp only [hD, mul_sub, mul_one, mul_ite, mul_zero, Finset.sum_sub_distrib, π.sum_one,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, norm, sub_self]
    simp only [D, mul_sub, Finset.sum_sub_distrib, sub_eq_zero] at hd
    refine hd.trans ?_
    simp only [v, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun z _ ↦ Finset.sum_congr rfl fun y _ ↦ mul_left_comm ..
  exact Matrix.eq_of_harmonic hrow (reaches P hirr b) (f := v) (g := fun _ ↦ v b)
    (fun x _ ↦ hv x) (fun x _ ↦ by
      rw [← Finset.sum_mul, sum_row_of_mem_rowStochastic hrow, one_mul])
    (fun x hx ↦ congrArg v (Set.mem_singleton_iff.mp hx)) a

end StochasticMatrix
