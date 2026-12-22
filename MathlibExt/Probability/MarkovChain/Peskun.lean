/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Probability.MarkovChain.FirstEntryTime
public import MathlibExt.Probability.DirichletForm.Finite
public import Mathlib.Probability.Moments.Variance
import MathlibExt.LinearAlgebra.Matrix.PowApplyPos
import MathlibExt.Probability.MarkovChain.AbsorptionExpansion
public import MathlibExt.Probability.MarkovChain.AbsoluteSpectralGap
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Peskun ordering of the stationary variance rate

Let a finite reversible chain start from its stationary law. For any centered
observable, increasing off-diagonal transition probabilities while retaining the
same reversible law cannot increase the variance rate of the additive sums. This
is a statement about the long-run rate; it need not order even the three-step variances.

Use the reachable-boundary Poisson solver with one pinned state, then recover the
equation there by stationarity. First-step decompositions of the actual path sum and
its square give a telescoping formula for its variance at every horizon. The boundary
correction stays bounded even for a periodic chain. The limiting coefficient is
therefore determined by any Poisson potential.

For slow and fast potentials $g,h$, half the rate difference equals the slow energy
of $g-h$ plus the increase in the energy of $h$. Both terms are nonnegative. Equality
for a given observable holds exactly when $h$ is constant along each improved edge.

Source: D. Aldous and J. A. Fill, *Reversible Markov Chains and Random Walks on
Graphs* (2002, recompiled 2014), §2.3, pp. 34–35, (2.11)–(2.12), and §3.1.2,
Lemma 3.4 (Peskun, 1973), p. 62. The finite telescoping proof, exact variance gap
and its observable-specific equality criterion are derived here.
-/

noncomputable section
open MeasureTheory ProbabilityTheory Filter Finset Matrix
open MathlibExt.Probability.FiniteMarkovChain MathlibExt.Probability.DirichletForm
open MathlibExt.Probability.MarkovChainConstruction (markovChainMeasure)
open MathlibExt.Probability.AbsoluteSpectralGap (weightedPairing weightedPairing_eq_sum)
open MathlibExt.Probability.MarkovChainPath (shiftPath measurable_shiftPath)
open scoped ENNReal Topology Matrix
namespace MathlibExt.Probability.Peskun
variable {n : ℕ}
local notation "V" => Fin (n + 1)
local notation "Ω" => ℕ → Fin (n + 1)
local notation "Dist" => StochasticMatrix.Distribution n
private abbrev paths (P : StochasticMatrix n) (x : V) :=
  markovChainMeasure (finiteChainKernel P) (Measure.dirac x)
private def mix (w : V → ℝ) (P : StochasticMatrix n) := ∑ i, ENNReal.ofReal (w i) • paths P i

/-- **Chain with a prescribed starting distribution.** Sample the initial state from
$\pi$ and then sample the canonical Markov path from it. When $\pi$ is stationary
this is the stationary chain used to define the variance rate.

Source: Aldous–Fill,
[§2.3, pp. 34–35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=34). -/
@[expose] public def law (P : StochasticMatrix n) (π : Dist) : Measure Ω :=
  ∑ i, ENNReal.ofReal (π.val i) • markovChainMeasure (finiteChainKernel P) (Measure.dirac i)

/-- **Normalization of the path experiment.** The finite mixture has total mass one.

Source: stationary experiment in Aldous–Fill,
[§2.3, pp. 34–35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=34). -/
public instance law_probability (P : StochasticMatrix n) (π : Dist) :
    IsProbabilityMeasure (law P π) := by
  constructor; simp [law, ← ENNReal.ofReal_sum_of_nonneg (fun i _ ↦ π.nonneg i), π.sum_one]

/-- **Additive sum on a trajectory.** Observe $f$ at times $0,\ldots,m-1$; the
sum at horizon zero is empty. Later results concern the variance divided by $m$.

Source: Aldous–Fill,
[§2.3, (2.11), p. 35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=35). -/
@[expose] public def total (f : V → ℝ) (m : ℕ) (w : Ω) := ∑ k ∈ range m, f (w k)

/-- **Asymptotic variance rate.** The limit of the stationary path variance of the
additive sum divided by its horizon, used below only after proving convergence.
Equivalently, it is the limit of sample size times the variance of the sample mean.

Source: Aldous–Fill,
[§3.1.2, (3.12), p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62). -/
@[expose] public def rate (P : StochasticMatrix n) (π : Dist) (f : V → ℝ) :=
  limUnder atTop (fun m : ℕ ↦ variance (total f m) (law P π) / m)

private abbrev T (P : StochasticMatrix n) (g : V → ℝ) := P.toMatrix *ᵥ g
private abbrev avg (π : Dist) (g : V → ℝ) := ∑ i, π.val i * g i
private abbrev pair (π : Dist) (g h : V → ℝ) :=
  weightedPairing π.val g h
private lemma sum_stationary (P : StochasticMatrix n) (π : Dist) (hπ : P.IsStationary π)
    (g : V → ℝ) :
    avg π (T P g) = avg π g := by
  change (∑ i, π.val i * (∑ j, P.prob i j * g j)) = ∑ j, π.val j * g j
  simp_rw [mul_sum, ← mul_assoc]; rw [sum_comm]; apply sum_congr rfl; intro j _; rw [← sum_mul, hπ]
private lemma self_adj (P : StochasticMatrix n) (π : Dist) (h : P.DetailedBalance π) (g f : V → ℝ) :
    pair π g (T P f) = pair π (T P g) f := by
  unfold pair; simp only [weightedPairing_eq_sum]
  change (∑ i, π.val i * g i * ∑ j, P.prob i j * f j) = ∑ j, π.val j * (∑ i, P.prob j i * g i) * f j
  simp_rw [mul_sum, sum_mul]; rw [sum_comm]
  apply sum_congr rfl; intro j _; apply sum_congr rfl; intro i _
  calc _ = (π.val i * P.prob i j) * (g i * f j) := by ring
       _ = _ := by rw [h]; ring

/-- **Poisson potential.** The centered observable $f$ is the mean one-step loss of
$g$: $f=(I-P)g$. Adding a constant to $g$ does not change this equation.

Source: Poisson-equation formulation of Aldous–Fill,
[§2.3, (2.11)–(2.12), p. 35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=35),
derived here. -/
@[expose] public def IsPotential (P : StochasticMatrix n) (f g : V → ℝ) :=
  ∀ i, f i = g i - ∑ j, P.prob i j * g j

/-- **Existence without an aperiodicity hypothesis.** For a centered observable on a
finite irreducible reversible chain, there exists a Poisson potential pinned at zero
at state zero. Stationarity recovers the equation at the pinned state.

Source: Poisson-equation argument derived here for the variance rate in Aldous–Fill,
[§3.1.2, (3.12)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62). -/
public theorem exists_potential (P : StochasticMatrix n) (π : Dist) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) {f : V → ℝ} (hf : ∑ i, π.val i * f i = 0) :
    ∃ g, IsPotential P f g ∧ g 0 = 0 := by
  change avg π f = 0 at hf
  have hP : P.toMatrix ∈ rowStochastic ℝ V := mem_rowStochastic_iff_sum.mpr ⟨P.nonneg, P.row_sum⟩
  obtain ⟨g, ⟨off, pin⟩, _⟩ := Matrix.existsUnique_poisson hP (B := {(0 : V)})
    (fun x _ ↦ by
      obtain ⟨k, _, v⟩ := irr x 0; exact ⟨k, 0, rfl, by rwa [← P.matPow_eq_pow]⟩) f (fun _ ↦ 0)
  let d (i : V) := π.val i * (g i - (T P g) i - f i)
  have zero : ∑ i, d i = 0 := by
    simp only [d, mul_sub, sum_sub_distrib]
    change avg π g - avg π (T P g) - avg π f = 0
    rw [sum_stationary P π (P.detailedBalance_isStationary π bal), hf]; ring
  have other (i : V) (hi : i ≠ 0) : d i = 0 := by
    have o := off i hi; dsimp only [d]
    change π.val i * (g i - (∑ j, P.toMatrix i j * g j) - f i) = 0
    rw [o]; ring
  rw [sum_eq_single_of_mem 0 (mem_univ _) (fun i _ hi ↦ other i hi)] at zero
  refine ⟨g, ?_, pin 0 rfl⟩; intro i
  have h : d i = 0 := by
    by_cases eq : i = 0
    · exact eq ▸ zero
    · exact other i eq
  have z := (mul_eq_zero.mp h).resolve_left
    (P.distribution_pos_of_irreducible_detailedBalance π irr bal i).ne'
  change g i - (∑ j, P.prob i j * g j) - f i = 0 at z; linarith only [z]

private lemma mix_integral (P : StochasticMatrix n) (w : V → ℝ) (hw : ∀ i, 0 ≤ w i) (F : Ω → ℝ)
    (hi : ∀ i, Integrable F (paths P i)) :
    (∫ z, F z ∂mix w P) = ∑ i, w i * (∫ z, F z ∂paths P i) := by
  unfold mix
  rw [integral_finsetSum_measure (fun i _ ↦ (hi i).smul_measure ENNReal.ofReal_ne_top)]
  simp [integral_smul_measure, ENNReal.toReal_ofReal (hw _)]
private lemma shift (P : StochasticMatrix n) (x : V) :
    (paths P x).map (shiftPath 1) = mix (P.prob x) P := by
  ext E mE; rw [Measure.map_apply (measurable_shiftPath 1) mE]
  unfold mix; rw [_root_.sum_apply]; simp only [_root_.smul_apply, smul_eq_mul]
  rw [← ofReal_measureReal (measure_ne_top (paths P x) _), measureReal_def,
    measureReal_preimage_shiftPath_one P x mE,
    ENNReal.ofReal_sum_of_nonneg (fun y _ ↦ mul_nonneg (P.nonneg x y) ENNReal.toReal_nonneg)]
  apply sum_congr rfl; intro y _
  rw [ENNReal.ofReal_mul (P.nonneg ..), ENNReal.ofReal_toReal (measure_ne_top _ _)]
private lemma shift_integral (P : StochasticMatrix n) (x : V) (F : Ω → ℝ) (hm : Measurable F)
    (hi : ∀ i, Integrable F (paths P i)) :
    (∫ z, F (shiftPath 1 z) ∂paths P x) =
      (T P (fun i ↦ ∫ z, F z ∂paths P i)) x := by
  rw [← integral_map (measurable_shiftPath 1).aemeasurable hm.aestronglyMeasurable, shift,
    mix_integral P _ (P.nonneg x) F hi]; rfl
private lemma first (f : V → ℝ) (m : ℕ) (z : Ω) :
    total f (m + 1) z = f (z 0) + total f m (shiftPath 1 z) := by
  unfold total; rw [sum_range_succ']; simp [shiftPath, add_comm]
private lemma meas (f : V → ℝ) (m : ℕ) : Measurable (total f m) := by
  unfold total
  exact Finset.measurable_fun_sum _ fun k _ ↦ Measurable.of_discrete.comp (measurable_pi_apply k)
private lemma bound (f : V → ℝ) (m : ℕ) (z : Ω) : |total f m z| ≤ m * (∑ i, |f i|) := calc
  _ ≤ ∑ k ∈ range m, |f (z k)| := abs_sum_le_sum_abs ..
  _ ≤ ∑ _ ∈ range m, ∑ i, |f i| := sum_le_sum fun k _ ↦
    single_le_sum (fun i _ ↦ abs_nonneg (f i)) (mem_univ (z k))
  _ = _ := by simp
private lemma lp (f : V → ℝ) (m : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    MemLp (total f m) 2 μ :=
  MemLp.of_bound (meas f m).aestronglyMeasurable _
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact bound f m z)
private lemma lp_shift (f : V → ℝ) (m : ℕ) (μ : Measure Ω) [IsFiniteMeasure μ] :
    MemLp (fun z ↦ total f m (shiftPath 1 z)) 2 μ :=
  MemLp.of_bound ((meas f m).comp (measurable_shiftPath 1)).aestronglyMeasurable _
    (.of_forall fun z ↦ by rw [Real.norm_eq_abs]; exact bound f m _)
private def M (P : StochasticMatrix n) (f : V → ℝ) (m : ℕ) (x : V) := ∫ z, total f m z ∂paths P x
private def J (P : StochasticMatrix n) (f : V → ℝ) (m : ℕ) (x : V) :=
  ∫ z, (total f m z) ^ 2 ∂paths P x
private lemma mstep (P : StochasticMatrix n) (f : V → ℝ) (m : ℕ) (x : V) :
    M P f (m + 1) x = f x + (T P (M P f m)) x := by
  unfold M
  rw [integral_congr_ae (g := fun z ↦ f x + total f m (shiftPath 1 z))
    (by filter_upwards [ae_eval_zero_markovChainMeasure P x] with z hz; rw [first, hz]),
    integral_add (integrable_const _) ((lp_shift f m _).integrable (by norm_num)), integral_const,
    shift_integral P x _ (meas f m) (fun i ↦ (lp f m _).integrable (by norm_num))]; simp
private lemma translate_sq {μ : Measure Ω} [IsProbabilityMeasure μ] (c : ℝ) {F : Ω → ℝ}
    (h : MemLp F 2 μ) :
    (∫ z, (c + F z) ^ 2 ∂μ) = c ^ 2 + 2 * c * (∫ z, F z ∂μ) + (∫ z, (F z) ^ 2 ∂μ) := by
  have hi := h.integrable (by norm_num : (1 : ℝ≥0∞) ≤ 2)
  have hL : Integrable (fun z ↦ c ^ 2 + (2 * c) * F z) μ :=
    (integrable_const _).add (hi.const_mul _)
  simp_rw [show ∀ z, (c + F z) ^ 2 = (c ^ 2 + 2 * c * F z) + (F z) ^ 2 from fun z ↦ by ring]
  rw [integral_add hL h.integrable_sq,
    integral_add (integrable_const (c ^ 2)) (hi.const_mul (2 * c)), integral_const,
    integral_const_mul]; simp
private lemma jstep (P : StochasticMatrix n) (f : V → ℝ) (m : ℕ) (x : V) :
    J P f (m + 1) x = (f x) ^ 2 + 2 * f x * (T P (M P f m)) x + (T P (J P f m)) x := by
  have a := shift_integral P x (total f m) (meas f m)
    (fun i ↦ (lp f m (paths P i)).integrable (by norm_num))
  have b := shift_integral P x (fun z ↦ (total f m z) ^ 2) ((meas f m).pow_const 2)
    (fun i ↦ (lp f m (paths P i)).integrable_sq)
  unfold J
  rw [integral_congr_ae (g := fun z ↦ (f x + total f m (shiftPath 1 z)) ^ 2)
    (by filter_upwards [ae_eval_zero_markovChainMeasure P x] with z hz; rw [first, hz])]
  rw [translate_sq _ (lp_shift f m (paths P x)), a, b]; rfl

private lemma pair_def (π : Dist) (f g : V → ℝ) : pair π f g = ∑ i, π.val i * f i * g i :=
  weightedPairing_eq_sum ..
private lemma psub (π : Dist) (u v w : V → ℝ) : pair π u (v - w) = pair π u v - pair π u w := by
  simp only [pair_def, Pi.sub_apply, mul_sub, sum_sub_distrib]
private lemma psubL (π : Dist) (u v w : V → ℝ) : pair π (u - v) w = pair π u w - pair π v w := by
  simp only [pair_def, Pi.sub_apply, mul_sub, sub_mul, sum_sub_distrib]
private lemma psymm (π : Dist) (u v : V → ℝ) : pair π u v = pair π v u := by
  simp only [pair_def]; apply sum_congr rfl; intro i _; ring
private def iter (P : StochasticMatrix n) (m : ℕ) (g : V → ℝ) := P.toMatrix ^ m *ᵥ g
private lemma it0 (P : StochasticMatrix n) (g : V → ℝ) : iter P 0 g = g := by simp [iter]
private lemma its (P : StochasticMatrix n) (m : ℕ) (g : V → ℝ) :
    iter P (m + 1) g = T P (iter P m g) := by
  simp [iter, pow_succ', mulVec_mulVec]
private lemma mean_cond {P : StochasticMatrix n} {f g : V → ℝ} (hg : IsPotential P f g)
    (m : ℕ) : M P f m = g - iter P m g := by
  induction m with
  | zero => funext x; simp [M, total, it0]
  | succ m ih =>
    funext x; rw [mstep, ih, its, hg x]; simp only [Pi.sub_apply, Matrix.mulVec_sub]
    change _ - (T P g) x + ((T P g) x - (T P (iter P m g)) x) = _; ring
private lemma avg_iter (P : StochasticMatrix n) (π : Dist) (h : P.IsStationary π) (g : V → ℝ)
    (m : ℕ) : avg π (iter P m g) = avg π g := by
  induction m with
  | zero => rw [it0]
  | succ m ih => rw [its, sum_stationary P π h, ih]
private lemma variance_eq {P : StochasticMatrix n} {π : Dist} (hπ : P.IsStationary π) {f g : V → ℝ}
    (hg : IsPotential P f g) (m : ℕ) :
    variance (total f m) (law P π) = avg π (J P f m) := by
  have e : (∫ z, total f m z ∂law P π) = avg π (M P f m) :=
    mix_integral P _ π.nonneg _ (fun i ↦ (lp f m _).integrable (by norm_num))
  have z : avg π (M P f m) = 0 := by
    rw [mean_cond hg]; change (∑ i, π.val i * (g i - iter P m g i)) = 0
    simp only [mul_sub, sum_sub_distrib]; exact sub_eq_zero.mpr (avg_iter P π hπ g m).symm
  rw [variance_eq_sub (lp f m _), e, z, zero_pow (by decide : 2 ≠ 0), sub_zero]
  exact mix_integral P _ π.nonneg _ (fun i ↦ (lp f m _).integrable_sq)
private lemma j_avg (P : StochasticMatrix n) (π : Dist) (hπ : P.IsStationary π) (f : V → ℝ)
    (m : ℕ) :
    avg π (J P f (m + 1)) = avg π (J P f m) + 2 * pair π f (M P f (m + 1)) - pair π f f := by
  have z (i : V) : π.val i * J P f (m + 1) i = π.val i * (T P (J P f m)) i +
      2 * (π.val i * f i * M P f (m + 1) i) - π.val i * f i * f i := by
    rw [jstep, mstep]; ring
  change (∑ i, π.val i * J P f (m + 1) i) = _
  simp_rw [z, sum_sub_distrib, sum_add_distrib, ← mul_sum]; rw [← pair_def, ← pair_def]
  change avg π (T P (J P f m)) + _ - _ = _; rw [sum_stationary P π hπ]

/-- **Variance coefficient from a Poisson potential.** For $f=(I-P)g$ this equals
$2\langle f,g\rangle_\pi-\langle f,f\rangle_\pi$. It is the variance rate when
$\pi$ is stationary and the chain reversible; the finite-time identity below gives
the boundary correction.

Source: Poisson-equation form derived here from Aldous–Fill,
[§2.3, (2.11)–(2.12), p. 35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=35). -/
@[expose] public def coefficient (π : Dist) (f g : V → ℝ) :=
  2 * weightedPairing π.val f g -
    weightedPairing π.val f f

/-- **Exact stationary variance with its finite-horizon correction.** For a Poisson
potential $g$ and horizon $m$, the variance differs from $m$ times the limiting
coefficient by $2\langle g,(P^{m+1}-P)g\rangle_\pi$. This identity also holds for
periodic chains; its correction is bounded uniformly in $m$.

Source: finite telescoping identity derived here from the stationary-sum calculation
of Aldous–Fill, [§2.3, pp. 34–35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=34). -/
public theorem variance_exact (P : StochasticMatrix n) (π : Dist) (bal : P.DetailedBalance π)
    {f g : V → ℝ} (hg : IsPotential P f g) (m : ℕ) :
    variance (total f m) (law P π) = m * coefficient π f g +
      2 * (weightedPairing π.val g (P.toMatrix ^ (m + 1) *ᵥ g) -
        weightedPairing π.val g (P.toMatrix *ᵥ g)) := by
  have stat := P.detailedBalance_isStationary π bal
  rw [variance_eq stat hg]
  change avg π (J P f m) = m * (2 * pair π f g - pair π f f) +
    2 * (pair π g (iter P (m + 1) g) - pair π g (T P g))
  induction m with
  | zero => rw [its, it0]; simp [avg, J, total]
  | succ m ih =>
    have obs : f = g - T P g := funext hg
    have e : pair π f (iter P (m + 1) g) =
        pair π g (iter P (m + 1) g) - pair π g (iter P (m + 2) g) := by
      nth_rw 1 [obs]; rw [psubL, its P (m + 1), self_adj P π bal]
    rw [j_avg P π stat, ih, mean_cond hg, psub, e]; push_cast; ring

private lemma lag_bound (P : StochasticMatrix n) (π : Dist) (g : V → ℝ) (m : ℕ) :
    |pair π g (iter P m g)| ≤ (∑ i, |g i|) ^ 2 := by
  let C := ∑ i, |g i|
  have pos : 0 ≤ C := sum_nonneg fun i _ ↦ abs_nonneg _
  have one (i) : |g i| ≤ C := single_le_sum (fun j _ ↦ abs_nonneg (g j)) (mem_univ i)
  have boundG (k i) : |iter P k g i| ≤ C := by
    induction k generalizing i with
    | zero => rw [it0]; exact one i
    | succ k ih =>
      rw [its]; change |∑ j, P.prob i j * iter P k g j| ≤ C
      calc
        _ ≤ ∑ j, |P.prob i j * iter P k g j| := abs_sum_le_sum_abs ..
        _ ≤ ∑ j, P.prob i j * C := by
          apply sum_le_sum; intro j _; rw [abs_mul, abs_of_nonneg (P.nonneg ..)]
          exact mul_le_mul_of_nonneg_left (ih j) (P.nonneg ..)
        _ = _ := by rw [← sum_mul, P.row_sum, one_mul]
  rw [pair_def]; calc
    _ ≤ ∑ i, |π.val i * g i * iter P m g i| := abs_sum_le_sum_abs ..
    _ ≤ ∑ i, π.val i * (C * C) := by
      apply sum_le_sum; intro i _; rw [abs_mul, abs_mul, abs_of_nonneg (π.nonneg _), mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul (one i) (boundG ..) (abs_nonneg _) pos) (π.nonneg i)
    _ = _ := by rw [← sum_mul, π.sum_one, one_mul, pow_two]

/-- **Convergence of the actual variance per step.** The stationary variance divided
by $m$ tends to its Poisson coefficient, with no aperiodicity or central limit theorem
required. A potential suffices; an irreducible chain has one for every centered $f$.

Source: Aldous–Fill,
[§2.3, (2.11)–(2.12), p. 35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=35)
and [§3.1.2, (3.12), p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62);
the finite-horizon proof is derived here. -/
public theorem tendsto_variance_rate (P : StochasticMatrix n) (π : Dist) (bal : P.DetailedBalance π)
    {f g : V → ℝ} (hg : IsPotential P f g) :
    Tendsto (fun m : ℕ ↦ variance (total f m) (law P π) / m) atTop (𝓝 (coefficient π f g)) := by
  let D (m : ℕ) := 2 * (pair π g (iter P (m + 1) g) - pair π g (T P g))
  let C := (∑ i, |g i|) ^ 2
  have b (m) : -4 * C ≤ D m ∧ D m ≤ 4 * C := by
    have a := abs_le.mp (lag_bound P π g (m + 1))
    have z := abs_le.mp (lag_bound P π g 1)
    rw [its P 0, it0] at z; dsimp [D, C]; constructor <;> linarith only [a.1, a.2, z.1, z.2]
  have z : Tendsto (fun m : ℕ ↦ D m / m) atTop (𝓝 0) :=
    tendsto_bdd_div_atTop_nhds_zero (.of_forall fun m ↦ (b m).1)
      (.of_forall fun m ↦ (b m).2) tendsto_natCast_atTop_atTop
  have t := (tendsto_const_nhds (x := coefficient π f g)).add z
  rw [add_zero] at t; apply t.congr'
  filter_upwards [eventually_gt_atTop 0] with m hm
  rw [variance_exact P π bal hg]; change _ = (_ + D m) / (m : ℝ)
  field_simp [show (m : ℝ) ≠ 0 by exact_mod_cast hm.ne']

/-- **Value of the variance rate.** Evaluate the limit on any Poisson solution,
including a non-normalized one; its additive constant has no effect on the limit.

Source: Aldous–Fill,
[§3.1.2, (3.12)](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62),
written using the finite Poisson equation. -/
public theorem rate_eq (P : StochasticMatrix n) (π : Dist) (bal : P.DetailedBalance π) {f g : V → ℝ}
    (hg : IsPotential P f g) : rate P π f = coefficient π f g :=
  (tendsto_variance_rate P π bal hg).limUnder_eq

/-- **Stationary limit for every centered observable.** For an irreducible reversible
finite chain the normalized variances converge to `rate`, and that rate is nonnegative.
No potential needs to be supplied and no assumption is made about the period.

Source: Aldous–Fill,
[§2.3, (2.11)–(2.12), p. 35](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=35)
and [Lemma 3.4](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62). -/
public theorem stationary_limit (P : StochasticMatrix n) (π : Dist) (irr : P.IsIrreducible)
    (bal : P.DetailedBalance π) {f : V → ℝ} (hf : ∑ x, π.val x * f x = 0) :
    Tendsto (fun m : ℕ ↦ variance (total f m) (law P π) / m) atTop (𝓝 (rate P π f)) ∧
      0 ≤ rate P π f := by
  obtain ⟨g, hg, _⟩ := exists_potential P π irr bal hf
  rw [rate_eq P π bal hg]; have conv := tendsto_variance_rate P π bal hg
  exact ⟨conv, ge_of_tendsto conv (.of_forall fun m ↦ div_nonneg (variance_nonneg _ _)
    (Nat.cast_nonneg m))⟩

private abbrev defect (P : StochasticMatrix n) (g : V → ℝ) := g - T P g
private abbrev energy (P : StochasticMatrix n) (π : Dist) (g : V → ℝ) :=
  form π.val (P.toMatrix - 1) g g
private lemma en_pair (P : StochasticMatrix n) (π : Dist) (bal : P.DetailedBalance π) (g : V → ℝ) :
    energy P π g = pair π g (defect P g) := by
  rw [pair_def]; exact form_sub_one_self_eq_sum_mul_sub_mulVec P.row_sum bal g
private lemma dadj (P : StochasticMatrix n) (π : Dist) (bal : P.DetailedBalance π) (f g : V → ℝ) :
    pair π f (defect P g) = pair π (defect P f) g := by
  unfold defect; rw [psub, psubL, self_adj P π bal]
private lemma linear (P : StochasticMatrix n) (u v : V → ℝ) :
    defect P (u - v) = defect P u - defect P v := by
  unfold defect T; rw [mulVec_sub]; abel
private lemma nonnegE (P : StochasticMatrix n) (π : Dist) (g : V → ℝ) : 0 ≤ energy P π g := by
  rw [energy, form_sub_one π.val (P := P.toMatrix) P.row_sum]
  apply mul_nonneg (by norm_num); apply sum_nonneg; intro x _
  apply sum_nonneg; intro y _; rw [mul_assoc (π.val x * P.toMatrix x y)]
  exact mul_nonneg (mul_nonneg (π.nonneg x) (P.nonneg x y)) (mul_self_nonneg _)

/-- **Peskun off-diagonal order.** $Q$ has at least the transition probability of
$P$ for every move to a different state. Row sums supply the opposite comparison
on the diagonal.

Source: Aldous–Fill,
[§3.1.2, Lemma 3.4, p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62),
after Peskun (1973). -/
@[expose] public def OffDiagonalLE (P Q : StochasticMatrix n) :=
  ∀ x y, x ≠ y → P.prob x y ≤ Q.prob x y

/-- **Peskun domination preserves irreducibility.** Any old path can keep its genuine
moves and omit its self-loops. A positive first step of the new chain also gives a
positive-length route when the starting and ending states coincide. No reversibility
or stationary distribution is needed for this support fact.

Source: support observation derived here for Aldous–Fill,
[§3.1.2, Lemma 3.4, p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62). -/
public theorem OffDiagonalLE.irreducible {P Q : StochasticMatrix n} (le : OffDiagonalLE P Q)
    (ip : P.IsIrreducible) : Q.IsIrreducible := by
  have reach (x y : V) : ∃ k, 0 < Q.matPow k x y := by
    obtain ⟨m, _, pos⟩ := ip x y
    have path := (Matrix.exists_pow_apply_pos_iff_reflTransGen (M := P.toMatrix) P.nonneg x y).mp
      ⟨m, by rwa [← P.matPow_eq_pow]⟩
    have lifts {i j : V} (p : 0 < P.toMatrix i j) :
        Relation.ReflTransGen (fun a b ↦ 0 < Q.toMatrix a b) i j := by
      by_cases eq : i = j
      · subst j; exact .refl
      · exact .single (p.trans_le (le i j eq))
    have lifted : Relation.ReflTransGen (fun a b ↦ 0 < Q.toMatrix a b) x y := by
      clear pos
      induction path with
      | refl => exact .refl
      | tail _ step ih => exact ih.trans (lifts step)
    obtain ⟨k, h⟩ :=
      (Matrix.exists_pow_apply_pos_iff_reflTransGen (M := Q.toMatrix) Q.nonneg x y).mpr lifted
    exact ⟨k, by rwa [Q.matPow_eq_pow]⟩
  intro x y
  obtain ⟨j, step⟩ : ∃ j, 0 < Q.prob x j := by
    by_contra! z; have e := Q.row_sum x
    rw [sum_eq_zero (fun k _ ↦ le_antisymm (z k) (Q.nonneg ..))] at e
    norm_num at e
  obtain ⟨k, h⟩ := reach j y
  exact ⟨k + 1, by omega, (mul_pos step h).trans_le
    (single_le_sum (f := fun b ↦ Q.prob x b * Q.matPow k b y)
      (fun b _ ↦ mul_nonneg (Q.nonneg ..) (Q.matPow_nonneg ..)) (mem_univ j))⟩

private def penalty (P Q : StochasticMatrix n) (π : Dist) (h : V → ℝ) (x y : V) :=
  π.val x * (Q.prob x y - P.prob x y) * (h x - h y) ^ 2
private lemma diffE (P Q : StochasticMatrix n) (π : Dist) (h : V → ℝ) :
    energy Q π h - energy P π h = (1 / 2) * ∑ x, ∑ y, penalty P Q π h x y := by
  unfold energy
  rw [form_sub_one π.val (P := Q.toMatrix) Q.row_sum,
    form_sub_one π.val (P := P.toMatrix) P.row_sum, ← mul_sub, ← sum_sub_distrib]
  congr 1; apply sum_congr rfl; intro x _
  rw [← sum_sub_distrib]; apply sum_congr rfl; intro y _
  dsimp [penalty, StochasticMatrix.toMatrix]; ring
private lemma pen_pos {P Q : StochasticMatrix n} (le : OffDiagonalLE P Q) (π : Dist) (h : V → ℝ)
    (x y : V) : 0 ≤ penalty P Q π h x y := by
  by_cases e : x = y
  · simp [penalty, e]
  · exact mul_nonneg (mul_nonneg (π.nonneg _) (sub_nonneg.mpr (le x y e))) (sq_nonneg _)
private lemma diff_pos {P Q : StochasticMatrix n} (le : OffDiagonalLE P Q) (π : Dist) (h : V → ℝ) :
    0 ≤ energy Q π h - energy P π h := by
  rw [diffE]
  exact mul_nonneg (by norm_num) (sum_nonneg (fun x _ ↦ sum_nonneg (fun y _ ↦ pen_pos le π h x y)))

/-- **Exact Peskun variance gap.** Let $g,h$ solve the Poisson equations for $P,Q$
for the same observable. The variance-rate difference is twice the sum of the
$P$-energy of $g-h$ and the increase of the Dirichlet energy at $h$. Under
off-diagonal domination both contributions are nonnegative separately. The identity
itself does not assume domination or a particular normalization of the potentials.

Source: gap decomposition derived here for Aldous–Fill,
[§3.1.2, Lemma 3.4, p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62)
(Peskun, 1973). -/
public theorem exact_gap (P Q : StochasticMatrix n) (π : Dist) (bp : P.DetailedBalance π)
    (bq : Q.DetailedBalance π) {f g h : V → ℝ} (pg : IsPotential P f g)
    (qh : IsPotential Q f h) :
    rate P π f - rate Q π f = 2 * (form π.val (P.toMatrix - 1) (g - h) (g - h) +
      (form π.val (Q.toMatrix - 1) h h - form π.val (P.toMatrix - 1) h h)) := by
  have fg : defect P g = f := (funext pg).symm; have fh : defect Q h = f := (funext qh).symm
  rw [rate_eq P π bp pg, rate_eq Q π bq qh]
  change (2 * pair π f g - pair π f f) - (2 * pair π f h - pair π f f) =
    2 * (energy P π (g - h) + (energy Q π h - energy P π h))
  rw [en_pair P π bp, en_pair Q π bq, en_pair P π bp, linear, fg, fh, psub, psubL, psubL,
    dadj P π bp g h, fg, psymm π g f, psymm π h f]; ring

/-- **Peskun's ordering for the actual variance rates.** Increasing all off-diagonal
transition probabilities in a finite irreducible reversible chain with the same
stationary law cannot increase the asymptotic variance of any centered observable.
This compares stationary long-run rates, not the variances at every finite horizon.

Source: Aldous–Fill,
[§3.1.2, Lemma 3.4, p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62),
after Peskun (1973). -/
public theorem rate_le (P Q : StochasticMatrix n) (π : Dist) (ip : P.IsIrreducible)
    (bp : P.DetailedBalance π) (bq : Q.DetailedBalance π) (le : OffDiagonalLE P Q)
    {f : V → ℝ} (hf : ∑ x, π.val x * f x = 0) : rate Q π f ≤ rate P π f := by
  obtain ⟨g, pg, _⟩ := exists_potential P π ip bp hf
  obtain ⟨h, qh, _⟩ := exists_potential Q π (le.irreducible ip) bq hf
  have e := exact_gap P Q π bp bq pg qh
  change rate P π f - rate Q π f = 2 * (energy P π (g - h) +
    (energy Q π h - energy P π h)) at e
  linarith only [e, nonnegE P π (g - h), diff_pos le π h]

/-- **Equality for an individual observable.** Under Peskun ordering, the asymptotic
rates agree exactly when a $Q$-Poisson potential for the observable is constant
on every edge whose off-diagonal probability was strictly increased. Thus a genuine
kernel improvement can leave the variance of a nonconstant observable unchanged.

Source: equality criterion derived here from `exact_gap` for the order in Aldous–Fill,
[§3.1.2, Lemma 3.4, p. 62](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=62). -/
public theorem rate_eq_iff (P Q : StochasticMatrix n) (π : Dist) (ip : P.IsIrreducible)
    (bp : P.DetailedBalance π) (bq : Q.DetailedBalance π) (le : OffDiagonalLE P Q)
    {f h : V → ℝ} (qh : IsPotential Q f h) :
    rate P π f = rate Q π f ↔ ∀ x y, x ≠ y → P.prob x y < Q.prob x y → h x = h y := by
  have stat := Q.detailedBalance_isStationary π bq
  have centered : ∑ i, π.val i * f i = 0 := by
    have v : f = defect Q h := funext qh
    rw [v]; simp only [defect, Pi.sub_apply, mul_sub, sum_sub_distrib]
    exact sub_eq_zero.mpr (sum_stationary Q π stat h).symm
  constructor
  · intro same; obtain ⟨g, pg, _⟩ := exists_potential P π ip bp centered
    have gap := exact_gap P Q π bp bq pg qh
    change rate P π f - rate Q π f = 2 * (energy P π (g - h) +
      (energy Q π h - energy P π h)) at gap
    have z : energy Q π h - energy P π h = 0 := by
      linarith only [gap, same, nonnegE P π (g - h), diff_pos le π h]
    rw [diffE] at z; have no : (∑ x, ∑ y, penalty P Q π h x y) = 0 := by linarith only [z]
    have nn := pen_pos le π h
    intro x y _ strict
    have row := (sum_eq_zero_iff_of_nonneg
      (fun i _ ↦ sum_nonneg (fun j _ ↦ nn i j))).mp no x (mem_univ _)
    have entry := (sum_eq_zero_iff_of_nonneg (fun j _ ↦ nn x j)).mp row y (mem_univ _)
    have coeff := mul_pos (P.distribution_pos_of_irreducible_detailedBalance π ip bp x)
      (sub_pos.mpr strict)
    exact sub_eq_zero.mp (pow_eq_zero_iff (by decide : 2 ≠ 0) |>.mp
      ((mul_eq_zero.mp entry).resolve_left coeff.ne'))
  · intro flat
    have ph : IsPotential P f h := by
      intro x; rw [qh x]; congr 1
      have drift (R : StochasticMatrix n) : (∑ y, R.prob x y * (h y - h x)) =
        (∑ y, R.prob x y * h y) - h x := by
        simp_rw [mul_sub, sum_sub_distrib, ← sum_mul, R.row_sum, one_mul]
      have e : (∑ y, Q.prob x y * (h y - h x)) = ∑ y, P.prob x y * (h y - h x) := by
        apply sum_congr rfl; intro y _; by_cases xy : x = y
        · simp [xy]
        · rcases lt_or_eq_of_le (le x y xy) with lt | eq
          · simp [flat x y xy lt]
          · rw [eq]
      rw [drift, drift] at e; linarith only [e]
    rw [rate_eq P π bp ph, rate_eq Q π bq qh]

end MathlibExt.Probability.Peskun
