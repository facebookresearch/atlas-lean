/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Mathlib.Analysis.ODE.ExistUnique
public import Mathlib.Analysis.Calculus.ContDiff.RCLike
public import MathlibExt.Probability.MarkovChain.FiniteJumpObservables
public import Mathlib.Analysis.Normed.Algebra.MatrixExponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Mathlib.Probability.Martingale.Basic
public import Mathlib.Topology.Order.Cadlag
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Spatial death-birth games and the extended replicator field

The finite generator acts on entire configurations, not just densities. The second, macroscopic
vector field uses three spatial coefficients; no convergence or identification of these
coefficients is assumed by the algebraic identities below.

Reference: Yu-Ting Chen, *The replicator equation in stochastic spatial evolutionary games*,
arXiv:2010.06025v3, §§1–5.
-/

@[expose] public section

namespace SpatialDeathBirth

noncomputable section

variable {E S : Type*} [Fintype E]

/-- For finite sites, the fitness of the individual at `y` in configuration `ξ` is
`1-w+w ∑ z, q(y,z) Π(ξ(y),ξ(z))`, with real kernel entries, payoffs and intensity.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §§1–2, (2.2). -/
def fitness (q : E → E → ℝ) (P : S → S → ℝ) (w : ℝ) (ξ : E → S) (y : E) : ℝ :=
  1 - w + w * ∑ z, q y z * P (ξ y) (ξ z)

/-- Fitness is positive at `y` if its finite row is nonnegative, `w ≥ 0`, and
`w+w∑ z, q(y,z)|Π(ξ(y),ξ(z))| < 1`. No normalization of this row is needed.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.1)–(2.2). -/
theorem fitness_pos (q : E → E → ℝ) (P : S → S → ℝ) {w : ℝ} (hw : 0 ≤ w) (ξ : E → S) (y : E)
    (hq : ∀ z, 0 ≤ q y z) (h : w + w * ∑ z, q y z * |P (ξ y) (ξ z)| < 1) :
    0 < fitness q P w ξ y := by
  have hb : -(∑ z, q y z * |P (ξ y) (ξ z)|) ≤ ∑ z, q y z * P (ξ y) (ξ z) := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_le_sum fun z _ => by
      simpa using mul_le_mul_of_nonneg_left (neg_abs_le (P (ξ y) (ξ z))) (hq z)
  unfold fitness
  linarith [mul_le_mul_of_nonneg_left hb hw]

/-- Given finite sites, `qʷ(x,y,ξ)` is `q(x,y) fitness(y)` divided by the sum of these weights
in row `x`. Division at zero is totalized to zero; a probability row with positive fitness has
positive denominator.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2). -/
def parentRate (q : E → E → ℝ) (P : S → S → ℝ) (w : ℝ) (ξ : E → S) (x y : E) : ℝ :=
  q x y * fitness q P w ξ y / ∑ z, q x z * fitness q P w ξ z

/-- For a nonnegative finite row of sum one and fitness positive at every site, the parent
rates are nonnegative, sum to one, and are positive precisely on positive entries of the row.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.1)–(2.2) and §3 preceding (3.3). -/
theorem parentRate_probability (q : E → E → ℝ) (P : S → S → ℝ) (w : ℝ) (ξ : E → S) (x : E)
    (hq : ∀ y, 0 ≤ q x y) (hrow : ∑ y, q x y = 1) (hf : ∀ y, 0 < fitness q P w ξ y) :
    (∀ y, 0 ≤ parentRate q P w ξ x y) ∧ (∑ y, parentRate q P w ξ x y) = 1 ∧
    ∀ y, 0 < parentRate q P w ξ x y ↔ 0 < q x y := by
  have hex : ∃ y, 0 < q x y := by
    by_contra! h
    have hz : ∀ y, q x y = 0 := fun y => le_antisymm (h y) (hq y)
    simp [hz] at hrow
  obtain ⟨z, hz⟩ := hex
  have hd : 0 < ∑ z, q x z * fitness q P w ξ z := Finset.sum_pos'
    (fun y _ => mul_nonneg (hq y) (hf y).le) ⟨z, Finset.mem_univ z, mul_pos hz (hf z)⟩
  refine ⟨fun y => div_nonneg (mul_nonneg (hq y) (hf y).le) hd.le, ?_, ?_⟩
  · simp only [parentRate, ← Finset.sum_div, div_self hd.ne']
  · intro y
    simp [parentRate, div_pos_iff_of_pos_right hd, mul_pos_iff_of_pos_right (hf y)]

/-- At zero intensity the parent rate equals the original kernel on each finite row of sum one,
for all payoffs, configurations and parent sites.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2)–(2.3). -/
theorem parentRate_zero (q : E → E → ℝ) (P : S → S → ℝ) (ξ : E → S) (x y : E)
    (hrow : ∑ z, q x z = 1) : parentRate q P 0 ξ x y = q x y := by
  simp [parentRate, fitness, hrow]

/-- The density of strategy `i` is the finite sum of site weights `π(x)` times its indicator
at `ξ(x)`. For general real weights it is a weighted count, not necessarily a probability.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.4). -/
def density [DecidableEq S] (π : E → ℝ) (ξ : E → S) (i : S) : ℝ :=
  ∑ x, π x * (if ξ x = i then 1 else 0)

variable [Fintype S]

/-- For finite sites and strategies, densities sum to one if the real site weights sum to one.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.4); summing the indicators. -/
theorem sum_density [DecidableEq S] (π : E → ℝ) (ξ : E → S) (hπ : ∑ x, π x = 1) :
    ∑ i, density π ξ i = 1 := by
  unfold density
  rw [Finset.sum_comm]
  simpa [← Finset.mul_sum] using hπ

/-- For finite sites and strategies, the rate-one death-birth generator on an observable `H`
sums its single-site copying increments against `qʷ(x,y,ξ)` and its overwrite increments against
mutation rates `μ j`. Real coefficients give an algebraic operator; nonnegative normalized parent
rates and nonnegative mutation rates give the Markov generator.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2)–(2.3). -/
def gameGenerator [DecidableEq E] (q : E → E → ℝ) (P : S → S → ℝ) (w : ℝ) (μ : S → ℝ)
    (H : (E → S) → ℝ) (ξ : E → S) : ℝ :=
  (∑ x, ∑ y, parentRate q P w ξ x y * (H (Function.update ξ x (ξ y)) - H ξ)) +
  ∑ x, ∑ j, μ j * (H (Function.update ξ x j) - H ξ)

/-- With finite sites and strategies and weights summing to one, the generator drift of density
`i` is the sum of the weighted copied-indicator differences plus `μ i - (∑ j, μ j) pᵢ`.
No sign hypotheses are needed for this algebraic formula.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.3)–(2.5), (3.4). -/
theorem gameGenerator_density [DecidableEq E] [DecidableEq S] (q : E → E → ℝ)
    (P : S → S → ℝ) (w : ℝ) (μ : S → ℝ) (π : E → ℝ) (hπ : ∑ x, π x = 1) (ξ : E → S) (i : S) :
    gameGenerator q P w μ (fun η => density π η i) ξ =
      (∑ x, ∑ y, parentRate q P w ξ x y * (π x *
        ((if ξ y = i then 1 else 0) - (if ξ x = i then 1 else 0)))) +
      (μ i - (∑ j, μ j) * density π ξ i) := by
  let f : S → ℝ := fun j => if j = i then 1 else 0
  have hd (x : E) (s : S) : density π (Function.update ξ x s) i - density π ξ i =
      π x * (f s - f (ξ x)) := FiniteJump.weighted_sum_update π f ξ x s
  unfold gameGenerator
  simp_rw [hd]
  congr 1
  calc
    (∑ x, ∑ j, μ j * (π x * (f j - f (ξ x)))) =
        ∑ x, (π x * (∑ j, μ j * f j) - (∑ j, μ j) * (π x * f (ξ x))) := by
          apply Finset.sum_congr rfl
          intro x _
          simp only [Finset.mul_sum, Finset.sum_mul, ← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl fun j _ => by ring
    _ = _ := by
      rw [Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.mul_sum, hπ, one_mul]
      simp [f, density]

/-- For a finite game, the product defect `L(pᵢpⱼ)-pᵢ Lpⱼ-pⱼ Lpᵢ` is the finite bracket rate:
for each copy or mutation add its rate times `π(x)²` times the product of the two indicator
increments at the updated site. This covers both diagonal and cross terms without a sign
assumption on the payoffs. For distinct `i,j`, mutation from `i` to `j` changes their indicators
by `-1,+1` and contributes `-π(x)² μ j`; the reverse change contributes `-π(x)² μ i`.
Sources: derived here from Yu-Ting Chen, arXiv:2010.06025v3, generator (2.3) and density (2.4).
The mutation cross term is not the one printed in (3.19): the two indicators multiplied in
each of its mutation terms refer to a strategy and its complement at the same site and time. -/
theorem density_bracket_rate [DecidableEq E] [DecidableEq S] (q : E → E → ℝ)
    (P : S → S → ℝ) (w : ℝ) (μ : S → ℝ) (π : E → ℝ) (ξ : E → S) (i j : S) :
    let d := fun (x : E) (s k : S) => (if s = k then 1 else 0 : ℝ) - (if ξ x = k then 1 else 0)
    let L := fun H => gameGenerator q P w μ H ξ
    L (fun η => density π η i * density π η j) - density π ξ i * L (fun η => density π η j) -
      density π ξ j * L (fun η => density π η i) =
      (∑ x, ∑ y, parentRate q P w ξ x y * π x ^ 2 * d x (ξ y) i * d x (ξ y) j) +
      ∑ x, ∑ s, μ s * π x ^ 2 * d x s i * d x s j := by
  intro d L
  have upd (x : E) (s k : S) : density π (Function.update ξ x s) k =
      density π ξ k + π x * d x s k := by
    have h := FiniteJump.weighted_sum_update π (fun u => if u = k then (1 : ℝ) else 0) ξ x s
    change density π (Function.update ξ x s) k - density π ξ k = π x * d x s k at h
    linarith
  dsimp only [L, gameGenerator]
  simp_rw [upd]
  simp only [mul_add, Finset.mul_sum, add_sub_add_comm, ← Finset.sum_sub_distrib]
  congr 1 <;> apply Finset.sum_congr rfl <;> intro x _ <;>
    apply Finset.sum_congr rfl <;> intro y _ <;> ring

/-- Spatially corrected payoff in (1.5): for three real lineage coefficients and any finite
strategy set, add the centered diagonal payoff times `k₂₃-k₃` and the mean antisymmetric payoff
times `k₀₃-k₃`. The frequency vector is allowed to be arbitrary real data.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.5). -/
def correction (P : S → S → ℝ) (k₂₃ k₀₃ k₃ : ℝ) (p : S → ℝ) (i : S) : ℝ :=
  (k₂₃ - k₃) * (P i i - ∑ j, P j j * p j) +
    (k₀₃ - k₃) * ∑ j, (P i j - P j i) * p j

/-- For finite strategies the mean base payoff of strategy `i` is `k₃ ∑ j, Π(i,j) pⱼ`.
No positivity or normalization is needed to define the polynomial.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.4). -/
def basePayoff (P : S → S → ℝ) (k₃ : ℝ) (p : S → ℝ) (i : S) : ℝ :=
  k₃ * ∑ j, P i j * p j

/-- The extended replicator–mutator polynomial for finite strategies, real payoff matrix,
lineage coefficients, selection intensity, mutation masses and frequencies: selection is
`w pᵢ (Fᵢ + F̃ᵢ - ∑ j, Fⱼ pⱼ)`; mutation is `μᵢ(1-pᵢ) - (∑ j ≠ i, μⱼ) pᵢ`, equivalently
`μᵢ - (∑ j, μⱼ) pᵢ`. Negative inputs are allowed polynomially.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.4)–(1.5), (2.13). -/
def replicatorDrift (P : S → S → ℝ) (k₂₃ k₀₃ k₃ w : ℝ) (μ p : S → ℝ) (i : S) : ℝ :=
  w * p i * (basePayoff P k₃ p i + correction P k₂₃ k₀₃ k₃ p i -
    ∑ j, basePayoff P k₃ p j * p j) + (μ i - (∑ j, μ j) * p i)

/-- For a finite set of strategies and any real payoff, the `p`-weighted mean of the spatial
correction is zero when `∑ i, p i = 1`, for any three real lineage coefficients.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.5); derived by exchanging the two indices. -/
theorem sum_correction (P : S → S → ℝ) (a b c : ℝ) (p : S → ℝ) (hp : ∑ i, p i = 1) :
    ∑ i, p i * correction P a b c p i = 0 := by
  let D := ∑ j, P j j * p j
  have hd : (∑ i, p i * (P i i - D)) = 0 := by
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hp, one_mul]
    simp [D, mul_comm]
  have hs : (∑ i, ∑ j, p i * ((P i j - P j i) * p j)) = 0 := by
    simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
    apply sub_eq_zero.mpr
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi (i : S) : p i * correction P a b c p i =
      (a-c) * (p i * (P i i-D)) + (b-c) * ∑ j, p i * ((P i j - P j i) * p j) := by
    rw [← Finset.mul_sum]
    unfold correction
    dsimp [D]
    ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, hd, hs]
  ring

/-- For real coefficients, on the unit-mass hyperplane of any finite strategy set, the
replicator–mutator vector field has coordinate sum zero.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.13); derived here using (1.5). -/
theorem sum_replicatorDrift (P : S → S → ℝ) (a b c w : ℝ) (μ p : S → ℝ)
    (hp : ∑ i, p i = 1) : ∑ i, replicatorDrift P a b c w μ p i = 0 := by
  let m := ∑ j, basePayoff P c p j * p j
  have hi (i : S) : replicatorDrift P a b c w μ p i =
      w * (basePayoff P c p i * p i + p i * correction P a b c p i - p i * m) +
        (μ i - (∑ j, μ j) * p i) := by unfold replicatorDrift; dsimp [m]; ring
  simp_rw [hi]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.sum_mul, sum_correction P a b c p hp, Finset.sum_sub_distrib, ← Finset.mul_sum, hp]
  dsimp [m]
  ring

/-- On any finite real unit-mass frequency vector, the limiting selection drift obtained
from a triple-pattern polynomial splits into the two corrected payoffs of (2.13). Here the
extended polynomial at indices `i,j,k` has a diagonal `j=k` term of weight `a-c`, a diagonal
`i=k` term of weight `b-c`, and a three-distinct-lineage term of weight `c`. Inputs and
payoffs need not be positive. The terms with equal first two indices cancel in the difference.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (5.4), (5.49) and the calculation following (5.49). -/
theorem closed_pattern_drift [DecidableEq S] (P : S → S → ℝ) (a b c : ℝ) (p : S → ℝ)
    (hp : ∑ j, p j = 1) (i : S) :
    let Q := fun i j k : S => p i * p j *
      ((if k = j then a-c else 0) + (if k = i then b-c else 0) + c * p k)
    (∑ j, ∑ k, P i k * Q j i k) - (∑ j, ∑ k, P j k * Q i j k) =
      p i * (basePayoff P c p i + correction P a b c p i - ∑ j, basePayoff P c p j * p j) := by
  intro Q
  have row (r x y : S) : (∑ k, P r k * Q x y k) =
      p x * p y * ((a-c) * P r y + (b-c) * P r x + basePayoff P c p r) := by
    calc (∑ k, P r k * Q x y k) = (p x * p y) * ∑ k,
        ((if k = y then (a-c) * P r y else 0) + (if k = x then (b-c) * P r x else 0) +
          c * (P r k * p k)) := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro k _
            by_cases hy : k = y <;> by_cases hx : k = x <;> subst_vars <;> simp_all [Q] <;> ring
      _ = _ := by simp [Finset.sum_add_distrib, ← Finset.mul_sum, basePayoff]
  simp_rw [row]
  have hr (j : S) : p j * p i * ((a-c) * P i i + (b-c) * P i j + basePayoff P c p i) -
      p i * p j * ((a-c) * P j j + (b-c) * P j i + basePayoff P c p j) =
      p i * (((a-c) * P i i + basePayoff P c p i) * p j - (a-c) * (P j j * p j) +
        (b-c) * ((P i j-P j i) * p j) - basePayoff P c p j * p j) := by ring
  rw [← Finset.sum_sub_distrib]
  simp_rw [hr]
  rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_sub_distrib,
    ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.mul_sum, hp]
  unfold correction
  ring

/-- For fixed coefficients on a finite strategy set, the extended field is continuously
differentiable on the whole real coordinate space, without a normalization or sign condition.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.4)–(1.5), (2.13); regularity derived here. -/
theorem contDiff_replicatorDrift (P : S → S → ℝ) (a b c w : ℝ) (μ : S → ℝ) :
    ContDiff ℝ 1 (replicatorDrift P a b c w μ) := by
  unfold replicatorDrift basePayoff correction
  fun_prop

/-- On a finite horizon, two continuous trajectories in the frequency cube with the same
initial vector and right derivatives equal to the extended replicator–mutator field coincide.
It suffices for the cube and right-derivative conditions to hold before the right endpoint;
all real payoffs, spatial coefficients, selection and mutation coefficients are allowed.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §5.2, (5.48); uniqueness derived here. -/
theorem replicator_solution_unique (P : S → S → ℝ) (a b c w : ℝ) (μ : S → ℝ)
    (X Y : ℝ → S → ℝ) (T : ℝ) (hX : ContinuousOn X (Set.Icc 0 T))
    (hY : ContinuousOn Y (Set.Icc 0 T)) (h₀ : X 0 = Y 0)
    (hx : ∀ t ∈ Set.Ico 0 T, X t ∈ Set.Icc (0 : S → ℝ) 1)
    (hy : ∀ t ∈ Set.Ico 0 T, Y t ∈ Set.Icc (0 : S → ℝ) 1)
    (hdX : ∀ t ∈ Set.Ico 0 T, HasDerivWithinAt X (replicatorDrift P a b c w μ (X t)) (Set.Ici t) t)
    (hdY : ∀ t ∈ Set.Ico 0 T,
      HasDerivWithinAt Y (replicatorDrift P a b c w μ (Y t)) (Set.Ici t) t) :
    Set.EqOn X Y (Set.Icc 0 T) := by
  obtain ⟨K, hK⟩ := (contDiff_replicatorDrift P a b c w μ).contDiffOn.exists_lipschitzOnWith
    one_ne_zero (convex_Icc (0 : S → ℝ) 1) isCompact_Icc
  exact ODE_solution_unique_of_mem_Icc_right (K := K) (v := fun _ => replicatorDrift P a b c w μ)
    (s := fun _ => Set.Icc (0 : S → ℝ) 1) (fun _ _ => hK) hX hdX hx hY hdY hy h₀

/-- The donation-game matrix on two strategies (`true` denotes cooperation): an opponent's
cooperation gives benefit `b`; a player's own cooperation costs `c`, for arbitrary real `b,c`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.15). -/
def donationPayoff (b c : ℝ) (i j : Bool) : ℝ :=
  (if j then b else 0) - (if i then c else 0)

/-- With two strategies at frequencies `u,1-u`, arbitrary real rates and constants, the
cooperator selection coefficient is `(k₂₃-k₀₃)b - (k₂₃+k₀₃-k₃)c`. Mutation contributes
`μ₁(1-u)-μ₀u`. This polynomial identity includes the pure states `u=0,1`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (1.4)–(1.5), (2.13), (2.15), §5.2; derived here. -/
theorem donation_drift (b c k₂₃ k₀₃ k₃ w u : ℝ) (μ : Bool → ℝ) :
    replicatorDrift (donationPayoff b c) k₂₃ k₀₃ k₃ w μ (fun i => if i then u else 1-u) true =
      w * ((k₂₃ - k₀₃) * b - (k₂₃ + k₀₃ - k₃) * c) * u * (1-u) +
        μ true * (1-u) - μ false * u := by
  simp [replicatorDrift, basePayoff, correction, donationPayoff]
  ring

/-- At an interior cooperator frequency and positive selection intensity, the selection term of
(2.17) is positive exactly when `b r > c`, for real benefit, cost and two-step return value `r`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.17); sign criterion derived here. -/
theorem donation_selection_pos_iff (b c r : ℝ) {w u : ℝ} (hw : 0 < w) (hu : 0 < u)
    (hu' : u < 1) : 0 < w * (b * r - c) * u * (1-u) ↔ c < b * r := by
  rw [mul_pos_iff_of_pos_right (sub_pos.mpr hu'), mul_pos_iff_of_pos_right hu,
    mul_pos_iff_of_pos_left hw, sub_pos]

/-- For positive cost, positive degree `k`, positive selection intensity and interior cooperator
frequency, the selection term with return probability `1/k` is positive iff `b/c > k`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.17) and the regular-graph discussion below it. -/
theorem regular_donation_selection_pos_iff {b c k w u : ℝ} (hc : 0 < c) (hk : 0 < k)
    (hw : 0 < w) (hu : 0 < u) (hu' : u < 1) :
    0 < w * (b * (1/k) - c) * u * (1-u) ↔ k < b/c := by
  rw [donation_selection_pos_iff _ _ _ hw hu hu', one_div, ← div_eq_mul_inv, lt_div_iff₀ hk,
    lt_div_iff₀ hc, mul_comm c k]

open MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Topology

/-- An `N`-site habitat has a nonnegative stochastic matrix `q` of zero diagonal with a positive
normalized reversible weight `π`, and every site reaches every other in some number of steps.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
structure Habitat (N : ℕ) where
  /-- The real-valued one-step transition matrix on the `N` sites.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  q : Matrix (Fin N) (Fin N) ℝ
  /-- The real stationary mass at each site; positivity, normalization and balance are below.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  π : Fin N → ℝ
  /-- Every transition weight is nonnegative.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  nonneg : ∀ x y, 0 ≤ q x y
  /-- Every transition row sums to one.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  row : ∀ x, ∑ y, q x y = 1
  /-- Each diagonal transition weight vanishes (equivalent to zero trace for nonnegative rows).
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  diagonal : ∀ x, q x x = 0
  /-- Each site is reachable from every site with positive probability in finitely many steps.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  irreducible : ∀ x y, ∃ k : ℕ, 0 < (q ^ k) x y
  /-- All stationary masses are strictly positive.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  positive : ∀ x, 0 < π x
  /-- The stationary masses sum to one.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  mass : ∑ x, π x = 1
  /-- The flux from `x` to `y` equals the reverse flux for every pair.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.1). -/
  balance : ∀ x y, π x * q x y = π y * q y x

variable {N : ℕ}

/-- For a finite habitat with a symmetric transition matrix whose nonzero row entries at `x`
are `1/k`, the two-step return probability at `x` is `1/k`. In particular this applies to the
simple random walk on a positive-degree `k`-regular undirected graph.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, discussion following Corollary 2.3, (2.17);
finite row calculation derived here. -/
theorem twoStepReturn_regular (G : Habitat N) (x : Fin N) (k : ℕ) (hs : G.q.IsSymm)
    (hrow : ∀ y, G.q x y = 0 ∨ G.q x y = (k : ℝ)⁻¹) :
    (G.q ^ 2) x x = (k : ℝ)⁻¹ := by
  rw [pow_two, Matrix.mul_apply]
  calc (∑ y, G.q x y * G.q y x) = ∑ y, G.q x y * (k : ℝ)⁻¹ := by
          refine Finset.sum_congr rfl fun y _ => ?_
          rw [hs.apply x y]
          rcases hrow y with h | h <;> simp [h]
    _ = _ := by rw [← Finset.sum_mul, G.row, one_mul]

/-- At zero selection the copying drift of every weighted density vanishes by detailed
balance; only `μᵢ-(∑ μ)pᵢ` remains. This holds for every finite reversible habitat, finite
strategy set, payoff matrix, real mutation weights, configuration and strategy.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2)–(2.5) and §3 preceding (3.21). -/
theorem neutral_density_drift [DecidableEq S] (G : Habitat N) (P : S → S → ℝ) (μ : S → ℝ)
    (ξ : Fin N → S) (i : S) : gameGenerator G.q P 0 μ (fun η => density G.π η i) ξ =
      μ i - (∑ j, μ j) * density G.π ξ i := by
  let f : Fin N → ℝ := fun x => if ξ x = i then 1 else 0
  have flip (x y : Fin N) : G.q x y * (G.π x * (f y-f x)) =
      G.π y * G.q y x * f y - G.π x * G.q x y * f x := by
    rw [← G.balance x y]
    ring
  change gameGenerator (fun x y => G.q x y) P 0 μ (fun η => density G.π η i) ξ = _
  rw [gameGenerator_density (fun x y => G.q x y) P 0 μ G.π G.mass ξ i]
  suffices h : (∑ x, ∑ y, G.q x y * (G.π x * (f y-f x))) = 0 by
    simp_rw [fun x y => parentRate_zero (fun x y => G.q x y) P ξ x y (G.row x)]
    exact (congrArg (fun z => z + (μ i - (∑ j, μ j) * density G.π ξ i)) h).trans (zero_add _)
  simp_rw [flip, Finset.sum_sub_distrib]
  exact sub_eq_zero.mpr Finset.sum_comm

omit [Fintype S] in
/-- With normalized kernel rows, let `B(y)=1-∑ q(y,z)Π(ξy,ξz)` and `A(x)=∑ q(x,y)B(y)`.
At any intensity with `1-w A(x)≠0`, the perturbed parent rate is exactly the neutral rate plus
`w q(x,y)(A(x)-B(y))` and the explicit rational second-order remainder.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2), (3.8). -/
theorem parentRate_expansion (G : Habitat N) (P : S → S → ℝ) (ξ : Fin N → S) (w : ℝ)
    (x y : Fin N) : let B := fun y => 1 - ∑ z, G.q y z * P (ξ y) (ξ z)
    let A := ∑ z, G.q x z * B z
    1 - w * A ≠ 0 → parentRate G.q P w ξ x y = G.q x y + w * G.q x y * (A-B y) +
      w^2 * G.q x y * A * (A-B y) / (1-w*A) := by
  intro B A h
  have hf (z) : fitness G.q P w ξ z = 1 - w * B z := by unfold fitness; dsimp [B]; ring
  have hden : (∑ z, G.q x z * fitness G.q P w ξ z) = 1 - w * A := by
    calc (∑ z, G.q x z * fitness G.q P w ξ z) = ∑ z, (G.q x z - w * (G.q x z * B z)) :=
          Finset.sum_congr rfl fun z _ => by rw [hf]; ring
      _ = _ := by rw [Finset.sum_sub_distrib, ← Finset.mul_sum, G.row]
  change G.q x y * fitness G.q P w ξ y / (∑ z, G.q x z * fitness G.q P w ξ z) = _
  rw [hden, hf]
  exact FiniteJump.tilted_ratio_expansion _ _ _ _ h

/-- For a finite habitat, `ν(1)` is the sum of the squared stationary masses.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2, preceding (2.6). -/
def Habitat.collisionMass (G : Habitat N) : ℝ := ∑ x, G.π x ^ 2

/-- For three labelled lineages on a finite habitat, at rate `q(x,y)` move every label at `x`
to `y`. The generator entry from `u` to `v` sums the change of the indicator of `v` over these
moves, so labels never separate after meeting.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §3, preceding (3.20); finite generator derived here. -/
def Habitat.lineageGenerator (G : Habitat N) : Matrix (Fin 3 → Fin N) (Fin 3 → Fin N) ℝ :=
  fun u v => ∑ x, ∑ y, G.q x y *
    ((if (fun i => if u i = x then y else u i) = v then 1 else 0) - (if u = v then 1 else 0))

/-- At a nonnegative time `t`, the expected value of a terminal observable of three coalescing
lineages started at `(x,y,z)` is its dot product with that row of `exp(tL)`. The formula is
extended to real `t`; the probability interpretation is only for nonnegative `t`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §3, (3.20) and §4, (4.4)–(4.6). -/
def Habitat.lineageMean (G : Habitat N) (t : ℝ) (x y z : Fin N) (f : (Fin 3 → Fin N) → ℝ) : ℝ :=
  let start : Fin 3 → Fin N := Fin.cases x (Fin.cases y fun _ => z)
  ∑ v, NormedSpace.exp (t • G.lineageGenerator) start v * f v

/-- The expected first meeting time of two independent stationary rate-one walkers is the
integral over positive times of their nonmeeting probability. Start two coalescing labels at
independent stationary sites and duplicate the second as a third label; before meeting the two
distinct labels evolve independently.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2 before (2.6) and §3, (3.22). -/
def Habitat.meetingScale (G : Habitat N) : ℝ :=
  ∫ t in Set.Ioi (0 : ℝ), ∑ x, ∑ y, G.π x * G.π y *
    G.lineageMean t x y y (fun v => if v 0 = v 1 then 0 else 1)

/-- Initialize three labels at positions `U₀,U₂,U₃` of a stationary discrete `q`-walk. At
nonnegative time `t`, average a terminal observable under their coalescing continuous-time law.
The starting triple has mass `π(x)q²(x,y)q(y,z)`; at negative times only the algebraic formula
is specified.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, following (3.5) and (4.4)–(4.6). -/
def Habitat.stationaryTripleMean (G : Habitat N) (t : ℝ) (f : (Fin 3 → Fin N) → ℝ) : ℝ :=
  ∑ x, ∑ y, ∑ z, G.π x * (G.q ^ 2) x y * G.q y z * G.lineageMean t x y z f

/-- For a finite habitat, the mixing time is the infimum of nonnegative `t` for which all rows
of `exp(t(q-I))` are within `(2e)⁻¹` of `π` in total variation (`½` times the ℓ¹ distance).
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.6)–(2.7). -/
def Habitat.mixingTime (G : Habitat N) : ℝ := sInf {t : ℝ | 0 ≤ t ∧ ∀ x,
  (∑ y, |NormedSpace.exp (t • (G.q - 1)) x y - G.π y|) / 2 ≤ (2 * Real.exp 1)⁻¹}

/-- The spectral gap is the infimum of `1-λ` over nonunit real eigenvalues of the finite
reversible transition matrix. Eigenvalues are witnessed by nonzero real eigenvectors; the
valid habitats have at least two sites by normalization and zero diagonal.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, §2 following (2.7). -/
def Habitat.gap (G : Habitat N) : ℝ := sInf {d : ℝ | ∃ r : ℝ, r ≠ 1 ∧ d = 1-r ∧
  ∃ f : Fin N → ℝ, f ≠ 0 ∧ ∀ x, (∑ y, G.q x y * f y) = r * f x}

/-- A positive slow time scale diverges, is negligible relative to the stationary meeting
scale `γ`, and satisfies `γν(1)exp(-ts) → 0` for every `t>0`. It satisfies either the
spectral-gap mixing bound or `t_mix/s (1+log(max(γ/t_mix,1))) → 0`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, Definition 4.1, (4.2)–(4.3). -/
def SlowScale {size : ℕ → ℕ} (G : (n : ℕ) → Habitat (size n)) (s : ℕ → ℝ) : Prop :=
  (∀ n, 0 < s n) ∧ Tendsto s atTop atTop ∧
  Tendsto (fun n => s n / (G n).meetingScale) atTop (𝓝 0) ∧
  (∀ t : ℝ, 0 < t → Tendsto (fun n => (G n).meetingScale * (G n).collisionMass *
    Real.exp (-t * s n)) atTop (𝓝 0)) ∧
  (Tendsto (fun n => (G n).meetingScale * (G n).collisionMass * Real.exp (-(G n).gap * s n))
    atTop (𝓝 0) ∨ Tendsto (fun n => (G n).mixingTime / s n *
      (1 + Real.log (max ((G n).meetingScale / (G n).mixingTime) 1))) atTop (𝓝 0))

/-- For a finite game, `ξ` solves the generator martingale problem if it is adapted, is càdlàg a.s.,
and for every real configuration observable `H`, `H(ξ_t) - ∫₀ᵗ LH(ξₛ) ds` is a martingale
under the specified probability law and filtration. `L` is the full copying and mutation
generator, not a proposed generator on densities. The strategy space has the discrete topology.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.2)–(2.5). -/
def IsGameLaw {Ω : Type*} [m : MeasurableSpace Ω]
    (G : Habitat N) (P : S → S → ℝ) (w : ℝ) (μ : S → ℝ) (ℱ : Filtration ℝ≥0 m)
    (law : ProbabilityMeasure Ω) (ξ : ℝ≥0 → Ω → Fin N → S) : Prop :=
  letI : TopologicalSpace S := ⊥
  letI : MeasurableSpace S := ⊤
  StronglyAdapted ℱ ξ ∧ (∀ᵐ ω ∂(law : Measure Ω), IsCadlag (fun t => ξ t ω)) ∧
    ∀ H : (Fin N → S) → ℝ, Martingale (fun t ω => H (ξ t ω) -
      ∫ s in (0 : ℝ)..(t : ℝ), gameGenerator G.q P w μ H (ξ s.toNNReal ω)) ℱ (law : Measure Ω)

/-- Under the finite game's full generator martingale problem, the weighted density minus its
integrated drift is a martingale for each strategy. The drift is the copied-indicator difference
weighted by `π qʷ`, plus `μᵢ-(∑ μ)pᵢ`.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, (2.4)–(2.5), (3.4). -/
theorem density_compensated_martingale {Ω : Type*} [m : MeasurableSpace Ω] [DecidableEq S]
    (G : Habitat N) (P : S → S → ℝ) (w : ℝ)
    (μ : S → ℝ) (ℱ : Filtration ℝ≥0 m) (law : ProbabilityMeasure Ω) (ξ : ℝ≥0 → Ω → Fin N → S)
    (h : IsGameLaw G P w μ ℱ law ξ) (i : S) :
    Martingale (fun t ω => density G.π (ξ t ω) i - ∫ s in (0 : ℝ)..(t : ℝ),
      ((∑ x, ∑ y, parentRate G.q P w (ξ s.toNNReal ω) x y * (G.π x *
        ((if ξ s.toNNReal ω y = i then 1 else 0) - (if ξ s.toNNReal ω x = i then 1 else 0)))) +
        (μ i - (∑ j, μ j) * density G.π (ξ s.toNNReal ω) i))) ℱ (law : Measure Ω) := by
  simpa only [gameGenerator_density G.q P w μ G.π G.mass] using h.2.2 (fun η => density G.π η i)

/-- On growing nonempty finite habitats the stationary masses are uniformly comparable to
`1/N` eventually. The positive time scale is slow; a common positive intensity bound satisfies
(2.1) for all configurations. Mutation masses are nonnegative and `θμ → μLim` componentwise;
`w → 0`, `wθ/(2γν(1)) → wLim`, and `wθ` is eventually bounded above.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, Definition 2.1 and Theorem 2.2(b),(d). -/
def IntermediateScaling {size : ℕ → ℕ} (G : (n : ℕ) → Habitat (size n)) (P : S → S → ℝ)
    (θ w : ℕ → ℝ) (μ : ℕ → S → ℝ) (wLim : ℝ) (μLim : S → ℝ) : Prop :=
  (∀ n, 0 < size n) ∧ Tendsto size atTop atTop ∧
  (∃ l u : ℝ, 0 < l ∧ ∀ᶠ n in atTop, ∀ x, (size n : ℝ) * (G n).π x ∈ Set.Icc l u) ∧
  SlowScale G θ ∧ (∃ W : ℝ, 0 < W ∧ ∀ n, w n ∈ Set.Icc 0 W ∧
    ∀ (ξ : Fin (size n) → S) y, W + W * (∑ z, (G n).q y z * |P (ξ y) (ξ z)|) < 1) ∧
  (∀ n i, 0 ≤ μ n i) ∧ (∀ i, Tendsto (fun n => μ n i * θ n) atTop (𝓝 (μLim i))) ∧
  Tendsto w atTop (𝓝 0) ∧ Tendsto (fun n => w n * θ n /
    (2 * (G n).meetingScale * (G n).collisionMass)) atTop (𝓝 wLim) ∧
  ∃ B : ℝ, ∀ᶠ n in atTop, w n * θ n ≤ B

/-- On some slow spatial scale `s` (Definition 4.1), for every positive time multiplier the
three scaled lineage-event probabilities converge to `a,b,c`: respectively `U₀` separate from
`U₂,U₃`, `U₂` separate from `U₀,U₃`, and all three separate. Each probability is multiplied by
`2γν(1)`. Lineage coordinates `0,1,2` denote the walk positions `U₀,U₂,U₃`. The limits depend
only on the habitats; there is no comparison with the time change of the game.
Sources: Yu-Ting Chen, arXiv:2010.06025v3, Theorem 2.2(c), Definition 4.1, (4.5)–(4.6),
with the two pair-separation events as displayed in (5.30)–(5.31). -/
def LineageLimits {size : ℕ → ℕ} (G : (n : ℕ) → Habitat (size n)) (a b c : ℝ) : Prop :=
  ∃ s : ℕ → ℝ, SlowScale G s ∧ ∀ t : ℝ, 0 < t →
    let V := fun n (f : (Fin 3 → Fin (size n)) → ℝ) =>
      2 * (G n).meetingScale * (G n).collisionMass * (G n).stationaryTripleMean (s n * t) f
    Tendsto (fun n => V n fun u => if u 0 ≠ u 1 ∧ u 0 ≠ u 2 then 1 else 0) atTop (𝓝 a) ∧
    Tendsto (fun n => V n fun u => if u 0 ≠ u 1 ∧ u 1 ≠ u 2 then 1 else 0) atTop (𝓝 b) ∧
    Tendsto (fun n => V n fun u => if u 0 ≠ u 1 ∧ u 1 ≠ u 2 ∧ u 0 ≠ u 2 then 1 else 0)
      atTop (𝓝 c)

end

end SpatialDeathBirth
