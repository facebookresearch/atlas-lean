/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Inv
public import Mathlib.Basic.Sign.Defs
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Data.Sym.Sym2
public import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Diffusion coefficients for GeoSSE counts and frequencies

An event changes several range counts at once. Its signed increment gives one column of the
jump matrix. The full count covariance retains these shared events. Only when specializing the
Itô coefficients to a diagonal count covariance do we obtain the marginal formulas (9)–(10).
Normalization is defined only before total extinction. Stationarity below refers to the
leading-order frequency drift, not to a stationary law of a stochastic process.

## References

* A. C. Soewongsono and M. J. Landis, “A Diffusion-Based Approach for Simulating Forward-in-Time
  State-Dependent Speciation and Extinction Dynamics”, *Bulletin of Mathematical Biology* 86
  (2024), 101, https://doi.org/10.1007/s11538-024-01337-6. Equation numbers below refer to
  https://arxiv.org/abs/2402.00246, §§2.3–2.7 and Appendix 7.3.
-/

@[expose] public section

open scoped BigOperators NNReal Matrix

namespace GeoSSE

/-- A jump channel pairs its nonnegative total intensity at the current counts with its signed
increment (−1, 0 or 1) in every state. One channel may change more than one coordinate.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (4)–(6), Fig. 3. -/
structure Channel (S : Type*) where
  /-- Rate of the event at the current population.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (4)–(6). -/
  intensity : ℝ≥0
  /-- Net change of each state count in one occurrence.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Fig. 3. -/
  jump : S → SignType

/-- Geographic states are precisely the nonempty subsets of a finite set of regions (represented
by finite sets, so the same type also describes finite ranges in a larger universe).
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
abbrev Range (R : Type*) := {s : Finset R // s.Nonempty}

/-- Nonnegative per-lineage rates: within-region speciation and local extinction per occupied
region, dispersal per ordered source/destination pair, and vicariance per unordered daughter pair.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4, Eqs. (13)–(14). -/
structure Rates (R : Type*) where
  /-- Within-region speciation.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eq. (13). -/
  withinRegion : R → ℝ≥0
  /-- Loss of an occupied region.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (13)–(14). -/
  extinction : R → ℝ≥0
  /-- Colonization from the first region to the second.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (13)–(14). -/
  dispersal : R → R → ℝ≥0
  /-- Splitting the parent's range into an unordered pair of nonempty, disjoint daughter ranges.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (13)–(14). -/
  vicariance : Sym2 (Finset R) → ℝ≥0

/-- Per parental range, a channel is indexed by an occupied region for speciation or loss,
a directed pair for dispersal, or the first daughter subset for a split.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4, Eqs. (13)–(14). -/
inductive Mechanism (R : Type*)
  /-- Within-region speciation indexed by the occupied region.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
  | speciate (region : R)
  /-- Local extinction indexed by the lost region.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
  | lose (region : R)
  /-- Dispersal indexed by an occupied source and a new destination.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
  | disperse (source destination : R)
  /-- Vicariance indexed by one nonempty proper daughter subset.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
  | split (daughter : Finset R)
  deriving DecidableEq, Fintype

/-- For nonnegative range counts `n`, a parent `p` and a mechanism, the total intensity is its
per-lineage rate times `n p`. Speciation adds an endemic lineage; loss removes the parent and
adds its reduced range unless it is empty; dispersal replaces the parent by its enlarged range.
A proper nonempty daughter subset and its complement each index half the same split intensity.
Inapplicable mechanisms have zero rate and zero jump.
Hypothesis: All four families of per-lineage rates are nonnegative.
Hypothesis: All component counts are nonnegative.
Hypothesis: Equality of regions is decidable.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4, Fig. 3 and Eqs. (13)–(15).
For dispersal we use the stated rule that the destination must be new to the parental range.
The printed loss sum in Eq. (14) excludes only the source region, not all occupied regions. -/
noncomputable def channel {R : Type*} [DecidableEq R] (r : Rates R) (n : Range R → ℝ≥0)
    (e : Range R × Mechanism R) : Channel (Range R) :=
  let p := e.1
  let inactive : Channel (Range R) := ⟨0, fun _ => 0⟩
  match e.2 with
  | .speciate k => if k ∈ p.val then
      ⟨n p * r.withinRegion k, fun i => if i.val = {k} then 1 else 0⟩ else inactive
  | .lose k => if k ∈ p.val then
      ⟨n p * r.extinction k, fun i => if i = p then -1 else
        if i.val = p.val.erase k then 1 else 0⟩ else inactive
  | .disperse k l => if k ∈ p.val ∧ l ∉ p.val then
      ⟨n p * r.dispersal k l, fun i => if i = p then -1 else
        if i.val = insert l p.val then 1 else 0⟩ else inactive
  | .split s => if s.Nonempty ∧ s ⊂ p.val then
      ⟨n p * r.vicariance (Sym2.mk s (p.val \ s)) / 2, fun i => if i = p then -1 else
        if i.val = s ∨ i.val = p.val \ s then 1 else 0⟩ else inactive

section Counts

variable {S E : Type*} [Fintype E]

/-- At a count vector `x` with finite channels `c` evaluated there, the jump generator on `f`
is the sum of intensity times `f(x + jump) − f(x)`. Real test functions extend off the lattice;
for the count chain the starting counts are nonnegative integers.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (4)–(6); generator derived here. -/
noncomputable def generator (c : E → Channel S) (x : S → ℝ) (f : (S → ℝ) → ℝ) : ℝ :=
  ∑ e, (c e).intensity * (f (fun i => x i + ((c e).jump i : ℝ)) - f x)

/-- For finite channels, the rate of jumps having the specified sign in coordinate `i` is the
sum of their intensities. Signs +1 and −1 give the up- and down-rates respectively.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (4)–(6). -/
noncomputable def signRate (c : E → Channel S) (i : S) (s : SignType) : ℝ :=
  ∑ e, if (c e).jump i = s then ((c e).intensity : ℝ) else 0

/-- For a finite event family the count drift at its current intensities is `Σₑ rₑ Δₑᵢ`.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eq. (7), Appendix 7.2. -/
noncomputable def countDrift (c : E → Channel S) (i : S) : ℝ :=
  ∑ e, (c e).intensity * ((c e).jump i : ℝ)

/-- For finite channels, entry `(i,j)` of the instantaneous count covariance is
`Σₑ rₑ Δₑᵢ Δₑⱼ`, including simultaneous changes in distinct coordinates.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eq. (8) for the diagonal;
the joint entries are derived here from the §2.4 events. -/
noncomputable def countCov (c : E → Channel S) : Matrix S S ℝ :=
  Matrix.of fun i j => ∑ e, (c e).intensity * ((c e).jump i : ℝ) * ((c e).jump j : ℝ)

/-- For any finite channel family at `x`, the generator on a coordinate and on a centered
product of coordinates gives the drift and the full covariance entry, respectively.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.2; joint case derived here. -/
theorem generator_moments (c : E → Channel S) (x : S → ℝ) (i j : S) :
    generator c x (fun y => y i) = countDrift c i ∧
    generator c x (fun y => (y i - x i) * (y j - x j)) = countCov c i j := by
  simp [generator, countDrift, countCov, mul_assoc]

/-- For finite unit-jump channels, marginal count drift is the up-rate minus the down-rate,
and the diagonal covariance is their sum. No independence of coordinates is assumed.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Lemma 2, Eqs. (7)–(8). -/
theorem count_moments (c : E → Channel S) (i : S) :
    countDrift c i = signRate c i 1 - signRate c i (-1) ∧
    countCov c i i = signRate c i 1 + signRate c i (-1) := by
  constructor
  · unfold countDrift signRate
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases (c e).jump i <;> norm_num
  · change (∑ e, (c e).intensity * ((c e).jump i : ℝ) * ((c e).jump i : ℝ)) = _
    unfold signRate
    rw [← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro e _
    cases (c e).jump i <;> norm_num

/-- For a finite family of nonnegative-intensity channels, the full count covariance is positive
semidefinite on any state type, even when off-diagonal entries are negative.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4; derived here by factorization. -/
theorem countCov_posSemidef (c : E → Channel S) : (countCov c).PosSemidef := by
  classical
  let D : Matrix S E ℝ := Matrix.of fun i e => ((c e).jump i : ℝ)
  let r : E → ℝ := fun e => (c e).intensity
  have h : (Matrix.diagonal r).PosSemidef := .diagonal fun e => (c e).intensity.coe_nonneg
  have hD : countCov c = D * Matrix.diagonal r * Dᴴ := by
    ext i j
    rw [Matrix.mul_apply]
    simp only [countCov, Matrix.of_apply, Matrix.mul_diagonal, Matrix.conjTranspose_apply,
      star_trivial, D, r]
    apply Finset.sum_congr rfl
    intro e _
    ring
  rw [hD]
  exact h.mul_mul_conjTranspose_same D

end Counts

/-- A living population is a nonnegative count vector on finitely many states whose total is
strictly positive. The diffusion allows real-valued counts, including zero in individual states.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.3 after Eq. (10). -/
abbrev LivingPopulation (S : Type*) [Fintype S] :=
  {x : S → ℝ≥0 // 0 < ∑ i, (x i : ℝ)}

section Frequencies

variable {S : Type*} [Fintype S]

/-- For a nonnegative population with positive total, `N` is the sum of all range counts.
Hypothesis: The set of states is finite.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.3 before Lemma 3. -/
noncomputable def total (x : LivingPopulation S) : ℝ := ∑ i, (x.val i : ℝ)

/-- For a nonnegative population of positive total `N`, the frequency of state `i` is `Nᵢ/N`.
Hypothesis: The set of states is finite.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.3 before Lemma 3. -/
noncomputable def frequency (x : LivingPopulation S) (i : S) : ℝ := x.val i / total x

/-- At any nonnegative population of positive total, every frequency is nonnegative and their
sum is one. The all-zero population is excluded, not assigned frequencies by division by zero.
Hypothesis: The set of states is finite.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.3 and Eq. (27). -/
theorem frequency_simplex (x : LivingPopulation S) :
    (∀ i, 0 ≤ frequency x i) ∧ ∑ i, frequency x i = 1 := by
  constructor
  · exact fun i => div_nonneg (x.val i).coe_nonneg x.property.le
  · simp only [frequency, ← Finset.sum_div]
    exact div_self x.property.ne'

variable [DecidableEq S]

/-- For finite states with decidable equality and nonnegative counts of positive total `N`,
the normalization Jacobian has entries `(δᵢⱼ − Πᵢ)/N`.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.3. -/
noncomputable def jacobian (x : LivingPopulation S) : Matrix S S ℝ :=
  Matrix.of fun i j => ((if i = j then (1 : ℝ) else 0) - frequency x i) / total x

/-- For finite states with decidable equality and nonnegative counts of positive total `N`,
the `(j,k)` entry of the Hessian of frequency `i` is `−(Jᵢⱼ + Jᵢₖ)/N`.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.3 (diagonal);
mixed entries derived here. -/
noncomputable def hessian (x : LivingPopulation S) (i j k : S) : ℝ :=
  -(jacobian x i j + jacobian x i k) / total x

private theorem ratio_partials (u N d e : ℝ) (hN : N ≠ 0) :
    let f := fun t : ℝ => (u + t * d) / (N + t)
    HasDerivAt f ((d - u / N) / N) 0 ∧
      HasDerivAt (fun t => (e - f t) / (N + t))
        (-((e - u / N) / N + (d - u / N) / N) / N) 0 := by
  intro f
  have hd := (hasDerivAt_id (0 : ℝ)).const_add N
  have hu := ((hasDerivAt_id (0 : ℝ)).mul_const d).const_add u
  have h₁ : HasDerivAt f ((d * N - u) / N ^ 2) 0 := by
    simpa [f] using hu.fun_div hd (by simpa using hN)
  have eq₁ : (d * N - u) / N ^ 2 = (d - u / N) / N := by field_simp
  rw [eq₁] at h₁
  refine ⟨h₁, ?_⟩
  have h₂ : HasDerivAt (fun t => (e - f t) / (N + t))
      ((-((d - u / N) / N) * N - (e - u / N)) / N ^ 2) 0 := by
    simpa [f] using (h₁.const_sub e).fun_div hd (by simpa using hN)
  convert h₂ using 1
  field_simp
  ring

/-- At nonnegative counts of positive total and for any coordinates `i,j,k`, varying count `k`
by `t` differentiates the frequency of `i` to `Jᵢₖ` and its `j`-partial to `Hᵢⱼₖ` at zero.
The rational expressions use the ambient extension, also at boundary points of the orthant.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.3; mixed case derived here. -/
theorem normalization_partials (x : LivingPopulation S) (i j k : S) :
    let g := fun t : ℝ => ((x.val i : ℝ) + t * (if i = k then 1 else 0)) / (total x + t)
    HasDerivAt g (jacobian x i k) 0 ∧
      HasDerivAt (fun t => ((if i = j then 1 else 0) - g t) / (total x + t))
        (hessian x i j k) 0 := by
  exact ratio_partials (x.val i) (total x) (if i = k then 1 else 0) (if i = j then 1 else 0)
    x.property.ne'

/-- At nonnegative counts of positive total, the frequency drift obtained from count drift `μ`
and count covariance `C` is `Σⱼ Jᵢⱼ μⱼ + (1/2)Σⱼₖ Hᵢⱼₖ Cⱼₖ` on a finite state space.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.1, Eq. (38) for diagonal
covariance; the full contraction is derived here. -/
noncomputable def frequencyDrift (x : LivingPopulation S) (μ : S → ℝ) (C : Matrix S S ℝ)
    (i : S) : ℝ :=
  ∑ j, (jacobian x i j * μ j + ∑ k, hessian x i j k * (C j k / 2))

/-- At nonnegative counts of positive total, the full frequency covariance for count covariance
`C` on finitely many states is the matrix `J C Jᵀ`, where `J` is the normalization Jacobian.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Appendix 7.1, Eq. (39) for marginal
variances under diagonal counts; joint form derived here. -/
noncomputable def frequencyCov (x : LivingPopulation S) (C : Matrix S S ℝ) : Matrix S S ℝ :=
  jacobian x * C * (jacobian x)ᵀ

/-- For nonnegative counts of positive total on finitely many states, positive semidefiniteness
of the count covariance implies positive semidefiniteness of the frequency covariance.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Hypothesis: The count covariance is positive semidefinite.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Lemma 3; matrix result derived here. -/
theorem frequencyCov_posSemidef (x : LivingPopulation S) {C : Matrix S S ℝ} (hC : C.PosSemidef) :
    (frequencyCov x C).PosSemidef := by
  simpa only [frequencyCov, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hC.mul_mul_conjTranspose_same (jacobian x)

private theorem jacobian_dot (x : LivingPopulation S) (i : S) (a : S → ℝ) :
    ∑ j, jacobian x i j * a j = (a i - frequency x i * ∑ j, a j) / total x := by
  simp only [jacobian, Matrix.of_apply, div_mul_eq_mul_div, sub_mul, ← Finset.sum_div,
    Finset.sum_sub_distrib, ← Finset.mul_sum, ite_mul, one_mul, zero_mul,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true]

/-- On a finite state space, at nonnegative counts with positive total `N` and for any count
drift `μ` and marginal standard deviations `σ`, replacing the count covariance by `diag(σ²)`
gives exactly Eqs. (9) and (10). This is not a diagonality assertion about the jump process.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Hypothesis: The input count covariance is taken to be diagonal, with entries σⱼ².
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Lemma 3, Eqs. (9)–(10). -/
theorem diagonal_frequency_coefficients (x : LivingPopulation S) (μ σ : S → ℝ) (i : S) :
    let C := Matrix.diagonal fun j => σ j ^ 2
    frequencyDrift x μ C i = 1 / total x * (μ i - σ i ^ 2 / total x) +
      frequency x i / total x * ∑ j, (-μ j + σ j ^ 2 / total x) ∧
    frequencyCov x C i i = (σ i / total x) ^ 2 * (1 - 2 * frequency x i) +
      (frequency x i / total x) ^ 2 * ∑ j, σ j ^ 2 := by
  dsimp only
  constructor
  · calc
      _ = ∑ j, jacobian x i j * (μ j - σ j ^ 2 / total x) := by
        unfold frequencyDrift
        apply Finset.sum_congr rfl
        intro j _
        simp [Matrix.diagonal_apply, ite_div, mul_ite, hessian]
        ring
      _ = _ := by
        rw [jacobian_dot]
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, Finset.sum_neg_distrib]
        ring
  · calc
      _ = ∑ j, ((if i = j then (1 - 2 * frequency x i) * σ j ^ 2 else 0) +
          frequency x i ^ 2 * σ j ^ 2) / total x ^ 2 := by
        rw [frequencyCov, Matrix.mul_apply]
        apply Finset.sum_congr rfl
        intro j _
        rw [Matrix.mul_diagonal, Matrix.transpose_apply]
        by_cases h : i = j <;> simp [jacobian, h] <;> ring
      _ = _ := by
        rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum]
        simp
        ring

private theorem sum_jacobian (x : LivingPopulation S) (j : S) : ∑ i, jacobian x i j = 0 := by
  simp [jacobian, ← Finset.sum_div, Finset.sum_sub_distrib, (frequency_simplex x).2]

private theorem sum_hessian (x : LivingPopulation S) (j k : S) : ∑ i, hessian x i j k = 0 := by
  simp [hessian, ← Finset.sum_div, Finset.sum_neg_distrib, Finset.sum_add_distrib, sum_jacobian]

/-- At positive total in a finite nonnegative population, the frequency drifts sum to zero and
every covariance row sums to zero, for any count drift and covariance matrix (no diagonal
approximation). Thus the summed frequency has zero instantaneous drift and variance.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.3; identities derived here. -/
theorem frequency_conservation (x : LivingPopulation S) (μ : S → ℝ) (C : Matrix S S ℝ) :
    (∑ i, frequencyDrift x μ C i) = 0 ∧ ∀ i, ∑ j, frequencyCov x C i j = 0 := by
  constructor
  · simp only [frequencyDrift, Finset.sum_add_distrib]
    rw [Finset.sum_comm (f := fun i j => jacobian x i j * μ j)]
    simp only [← Finset.sum_mul, sum_jacobian, zero_mul, Finset.sum_const_zero, zero_add]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro j _
    rw [Finset.sum_comm]
    simp [← Finset.sum_mul, sum_hessian]
  · intro i
    simp only [frequencyCov, Matrix.mul_apply, Matrix.transpose_apply]
    rw [Finset.sum_comm]
    simp [← Finset.mul_sum, sum_jacobian]

/-- Given a finite family of unit-jump channels on finitely many states at nonnegative counts
of positive total, the first-order (Jacobian-only) frequency drift vanishes in every state iff
each net up-rate is its frequency times the total net growth. Finite-size Itô corrections
are not included in this stationarity condition.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (7), (9); criterion derived here. -/
theorem leading_stationary_iff {E : Type*} [Fintype E] (x : LivingPopulation S)
    (c : E → Channel S) :
    (∀ i, ∑ j, jacobian x i j * countDrift c j = 0) ↔
      ∀ i, signRate c i 1 - signRate c i (-1) =
        frequency x i * ∑ j, (signRate c j 1 - signRate c j (-1)) := by
  simp only [jacobian_dot, div_eq_zero_iff, show total x ≠ 0 from x.property.ne',
    or_false, sub_eq_zero, (count_moments c _).1]

/-- For finite unit-jump channels on finitely many states at nonnegative counts of positive
total, equality of the up- and down-rates in every state suffices for zero leading frequency drift.
Hypothesis: The set of states is finite.
Hypothesis: Equality of states is decidable.
Hypothesis: The event family is finite.
Hypothesis: Channel intensities are nonnegative, and each coordinate increment is −1, 0, or 1.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Hypothesis: The up-rate equals the down-rate in every state.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.6; sufficiency derived from Eq. (9). -/
theorem leading_stationary_of_balance {E : Type*} [Fintype E] (x : LivingPopulation S)
    (c : E → Channel S) (h : ∀ i, signRate c i 1 = signRate c i (-1)) :
    ∀ i, ∑ j, jacobian x i j * countDrift c j = 0 := by
  apply (leading_stationary_iff x c).2
  simp [h]

end Frequencies

/-- For any finite geography with decidable region equality, nonnegative GeoSSE rates, and
nonnegative counts of positive total `N`, put `vᵢ = Pᵢ⁺+Pᵢ⁻`. The count drift and variance
are `Pᵢ⁺−Pᵢ⁻` and `vᵢ`. In the approximation that discards off-diagonal count covariances,
the two marginal Itô coefficients of `Πᵢ=Nᵢ/N` are the expressions below.
Hypothesis: The region set is finite and has decidable equality.
Hypothesis: All four families of per-lineage rates are nonnegative.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Hypothesis: The frequency approximation discards all off-diagonal count covariances.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §§2.3–2.4, Eqs. (7)–(10), (13)–(14). -/
theorem geosse_diffusion_coefficients {R : Type*} [Fintype R] [DecidableEq R] (r : Rates R)
    (x : LivingPopulation (Range R)) (i : Range R) :
    let c := channel r x.val
    let μ := countDrift c
    let v := fun j => signRate c j 1 + signRate c j (-1)
    let C := Matrix.diagonal fun j => countCov c j j
    μ i = signRate c i 1 - signRate c i (-1) ∧ countCov c i i = v i ∧
    frequencyDrift x μ C i = 1 / total x * (μ i - v i / total x) +
      frequency x i / total x * ∑ j, (-μ j + v j / total x) ∧
    frequencyCov x C i i = (Real.sqrt (v i) / total x) ^ 2 * (1 - 2 * frequency x i) +
      (frequency x i / total x) ^ 2 * ∑ j, v j := by
  intro c μ v C
  have hv (j) : countCov c j j = v j := (count_moments c j).2
  have hs (j) : Real.sqrt (v j) ^ 2 = v j :=
    Real.sq_sqrt (hv j ▸ (countCov_posSemidef c).diag_nonneg)
  refine ⟨(count_moments c i).1, hv i, ?_⟩
  simpa only [C, hv, hs] using diagonal_frequency_coefficients x μ (fun j => Real.sqrt (v j)) i

section TwoRegions

/-- The endemic state of a region has exactly that region as its range.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4. -/
def endemic {R : Type*} (k : R) : Range R := ⟨{k}, Finset.singleton_nonempty k⟩

/-- For two regions indexed by `Bool`, the widespread state occupies both regions.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4, Fig. 3. -/
def widespread : Range Bool := ⟨{false, true}, by decide⟩

private theorem sum_ranges (f : Range Bool → ℝ) :
    ∑ i, f i = f (endemic false) + f (endemic true) + f widespread := by
  rw [show (Finset.univ : Finset (Range Bool)) =
    {endemic false, endemic true, widespread} by decide]
  simp (config := {decide := true}) [Finset.sum_insert, add_assoc]

private theorem sum_mechanisms (f : Mechanism Bool → ℝ) : ∑ m, f m =
    f (.speciate false) + f (.speciate true) + f (.lose false) + f (.lose true) +
    f (.disperse false false) + f (.disperse false true) + f (.disperse true false) +
    f (.disperse true true) + f (.split ∅) + f (.split {false}) + f (.split {true}) +
    f (.split {false, true}) := by
  rw [show (Finset.univ : Finset (Mechanism Bool)) =
    {.speciate false, .speciate true, .lose false, .lose true, .disperse false false,
      .disperse false true, .disperse true false, .disperse true true, .split ∅,
      .split {false}, .split {true}, .split {false, true}} by
    ext m
    simp only [Finset.mem_univ, true_iff]
    cases m with
    | speciate k => cases k <;> simp
    | lose k => cases k <;> simp
    | disperse k l => cases k <;> cases l <;> simp
    | split s =>
      have allSets : ∀ t : Finset Bool,
          t = ∅ ∨ t = {false} ∨ t = {true} ∨ t = {false, true} := by decide
      rcases allSets s with h | h | h | h <;> simp [h]]
  simp (config := {decide := true}) [Finset.sum_insert, add_assoc]

/-- In two regions, for all nonnegative per-lineage rates and counts, the endemic count in region
`k` has drift `nₖ(wₖ−eₖ−dₖₗ) + nₖₗ(wₖ+b+eₗ)`, where `l` is the other region. The widespread
count gains both dispersal fluxes and loses its vicariance and two extinction fluxes.
Hypothesis: The geography consists of two regions.
Hypothesis: All four families of per-lineage rates are nonnegative.
Hypothesis: All component counts are nonnegative.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, §2.4 and Eqs. (44)–(46) for net fluxes. -/
theorem twoRegion_countDrift (r : Rates Bool) (n : Range Bool → ℝ≥0) :
    let b : ℝ := r.vicariance (Sym2.mk {false} {true})
    (∀ k, countDrift (channel r n) (endemic k) =
      n (endemic k) * ((r.withinRegion k : ℝ) - r.extinction k - r.dispersal k (!k)) +
      n widespread * ((r.withinRegion k : ℝ) + b + r.extinction (!k))) ∧
    countDrift (channel r n) widespread = n (endemic false) * (r.dispersal false true : ℝ) +
      n (endemic true) * (r.dispersal true false : ℝ) -
      n widespread * (b + r.extinction false + r.extinction true) := by
  have ha : ({false, true} : Finset Bool) \ {false} = {true} := by decide
  have hb : ({false, true} : Finset Bool) \ {true} = {false} := by decide
  have hswap : Sym2.mk ({true} : Finset Bool) {false} = Sym2.mk {false} {true} := Sym2.eq_swap
  constructor
  · intro k
    cases k <;>
      simp (config := {decide := true}) [countDrift, Fintype.sum_prod_type, sum_ranges,
        sum_mechanisms, channel, endemic, widespread, ha, hb, hswap] <;> ring
  · simp (config := {decide := true}) [countDrift, Fintype.sum_prod_type, sum_ranges,
      sum_mechanisms, channel, endemic, widespread, ha, hb, hswap]
    ring

/-- For positive-total two-region counts, suppose both endemic deficits `uₖ=eₖ+dₖₗ−wₖ` are
positive and both endemic drifts vanish. Put `vₖ=wₖ+b+eₗ` and
`D=uₐuᵦ+vₐuᵦ+vᵦuₐ`. The three frequencies are `vₐuᵦ/D`, `vᵦuₐ/D` and `uₐuᵦ/D`.
Full statewise balance also requires the widespread equation; no existence is assumed from the
rate inequalities alone.
Hypothesis: The geography consists of two regions.
Hypothesis: All four families of per-lineage rates are nonnegative.
Hypothesis: All component counts are nonnegative.
Hypothesis: The sum of all counts is strictly positive.
Hypothesis: Both endemic deficits are strictly positive.
Hypothesis: Both endemic count drifts vanish.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (29)–(31), (44)–(45);
normalized solution of the two balance equations derived here. -/
theorem twoRegion_balanced_frequencies (r : Rates Bool) (x : LivingPopulation (Range Bool)) :
    let u := fun k => (r.extinction k : ℝ) + r.dispersal k (!k) - r.withinRegion k
    let v := fun k => (r.withinRegion k : ℝ) + (r.vicariance (Sym2.mk {false} {true}) : ℝ) +
      r.extinction (!k)
    let D := u false * u true + v false * u true + v true * u false
    (∀ k, 0 < u k) → (∀ k, countDrift (channel r x.val) (endemic k) = 0) →
      frequency x (endemic false) = v false * u true / D ∧
      frequency x (endemic true) = v true * u false / D ∧
      frequency x widespread = u false * u true / D := by
  intro u v D hu hz
  have h (k : Bool) : (x.val (endemic k) : ℝ) * u k = x.val widespread * v k := by
    have hh := (twoRegion_countDrift r x.val).1 k
    rw [hz] at hh
    dsimp [u, v]
    linear_combination hh
  have hv (k : Bool) : 0 ≤ v k := by dsimp [v]; positivity
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (hu false) (hu true)) (mul_nonneg (hv false) (hu true).le))
    (mul_nonneg (hv true) (hu false).le)
  have hN : total x ≠ 0 := x.property.ne'
  have ht : total x = (x.val (endemic false) : ℝ) + x.val (endemic true) + x.val widespread :=
    sum_ranges _
  refine ⟨(div_eq_div_iff hN hD.ne').2 ?_, (div_eq_div_iff hN hD.ne').2 ?_,
    (div_eq_div_iff hN hD.ne').2 ?_⟩
  all_goals rw [ht]; dsimp only [D]
  · linear_combination (u true + v true) * h false - v false * h true
  · linear_combination (u false + v false) * h true - v true * h false
  · linear_combination -u true * h false - u false * h true

/-- Let `uₖ=eₖ+dₖₗ−wₖ` and `vₖ=wₖ+b+eₗ` for the other region `l`. Normalize the three
weights `(vₐuᵦ, vᵦuₐ, uₐuᵦ)` by their sum. The resulting nonnegative counts sum to one,
and all three count drifts vanish if and only if
`dₐᵦ vₐuᵦ + dᵦₐ vᵦuₐ = (b+eₐ+eᵦ)uₐuᵦ`. The two endemic drifts vanish independently of this
last equation: the compatibility condition is precisely the widespread state's balance.
Hypothesis: The geography consists of two regions.
Hypothesis: All four families of per-lineage rates are nonnegative.
Hypothesis: Both endemic deficits `uₐ` and `uᵦ` are strictly positive.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (29)–(31), (44)–(46);
the compatibility equivalence is derived here from the three count drifts. -/
theorem twoRegion_full_balance_iff (r : Rates Bool) :
    let b : ℝ := r.vicariance (Sym2.mk {false} {true})
    let u := fun k => (r.extinction k : ℝ) + r.dispersal k (!k) - r.withinRegion k
    let v := fun k => (r.withinRegion k : ℝ) + b + r.extinction (!k)
    let D := u false * u true + v false * u true + v true * u false
    let w := fun i : Range Bool => if i = endemic false then v false * u true
      else if i = endemic true then v true * u false else u false * u true
    let n := fun i => (w i / D).toNNReal
    (∀ k, 0 < u k) → (∑ i, (n i : ℝ)) = 1 ∧
      (∀ k, countDrift (channel r n) (endemic k) = 0) ∧
      ((∀ i, countDrift (channel r n) i = 0) ↔
        r.dispersal false true * (v false * u true) + r.dispersal true false * (v true * u false) =
          (b + r.extinction false + r.extinction true) * (u false * u true)) := by
  intro b u v D w n hu
  have hv (k : Bool) : 0 ≤ v k := by dsimp [v, b]; positivity
  have hD : 0 < D := add_pos_of_pos_of_nonneg
    (add_pos_of_pos_of_nonneg (mul_pos (hu false) (hu true)) (mul_nonneg (hv false) (hu true).le))
    (mul_nonneg (hv true) (hu false).le)
  have hk (k : Bool) : (n (endemic k) : ℝ) = v k * u (!k) / D := by
    have h : w (endemic k) = v k * u (!k) := by
      cases k <;> simp (config := {decide := true}) [w]
    change ((w (endemic k) / D).toNNReal : ℝ) = _
    rw [h, Real.coe_toNNReal _ (div_nonneg (mul_nonneg (hv k) (hu (!k)).le) hD.le)]
  have ha : (n (endemic false) : ℝ) = v false * u true / D := hk false
  have hb : (n (endemic true) : ℝ) = v true * u false / D := hk true
  have hz : (n widespread : ℝ) = u false * u true / D := by
    have h : w widespread = u false * u true := by simp (config := {decide := true}) [w]
    change ((w widespread / D).toNNReal : ℝ) = _
    rw [h, Real.coe_toNNReal _ (div_nonneg (mul_nonneg (hu false).le (hu true).le) hD.le)]
  have he (k : Bool) : countDrift (channel r n) (endemic k) = 0 := by
    rw [(twoRegion_countDrift r n).1, hk, hz]
    have heq : (r.withinRegion k : ℝ) - r.extinction k - r.dispersal k (!k) = -u k := by
      dsimp [u]; ring
    rw [heq]
    change v k * u (!k) / D * (-u k) + u false * u true / D * v k = 0
    have hprod : u false * u true = u k * u (!k) := by cases k <;> simp [mul_comm]
    rw [hprod]; ring
  have hw : countDrift (channel r n) widespread =
      (r.dispersal false true * (v false * u true) + r.dispersal true false * (v true * u false) -
        (b + r.extinction false + r.extinction true) * (u false * u true)) / D := by
    rw [(twoRegion_countDrift r n).2, ha, hb, hz]
    dsimp only [b]
    ring
  constructor
  · rw [sum_ranges, ha, hb, hz, ← add_div, ← add_div]
    apply (div_eq_iff hD.ne').2
    dsimp only [D]
    ring
  · refine ⟨he, ?_⟩
    constructor
    · intro h
      have hzero := div_eq_zero_iff.mp (hw.symm.trans (h widespread))
      exact sub_eq_zero.mp (hzero.resolve_right hD.ne')
    · intro h i
      have allRanges : ∀ j : Range Bool, j = endemic false ∨ j = endemic true ∨ j = widespread := by
        decide
      rcases allRanges i with hi | hi | hi
      · exact hi ▸ he false
      · exact hi ▸ he true
      · rw [hi, hw, h, sub_self, zero_div]

/-- For two regions with within-region rates 1, loss rates 1/10, and dispersal and split rates
1/2, there is a positive frequency vector with zero leading-order frequency drift in all three
states and strictly positive net count growth in each state. Thus balance is not necessary.
Sources: Soewongsono and Landis (2024), arXiv:2402.00246, Eqs. (7), (9), (44)–(46);
positive-growth example derived here from the two-region fluxes. -/
theorem symmetric_stationary_growth :
    let r : Rates Bool := ⟨fun _ => 1, fun _ => 1 / 10, fun _ _ => 1 / 2, fun _ => 1 / 2⟩
    ∃ x : LivingPopulation (Range Bool),
      (∀ i, 0 < frequency x i) ∧
      (∀ i, ∑ j, jacobian x i j * countDrift (channel r x.val) j = 0) ∧
      ∀ i, signRate (channel r x.val) i (-1) < signRate (channel r x.val) i 1 := by
  intro r
  let g := Real.sqrt 761
  have hg : 3 < g := Real.lt_sqrt_of_sq_lt (by norm_num)
  have hsq : g ^ 2 = 761 := Real.sq_sqrt (by norm_num)
  let a : ℝ≥0 := ⟨11 + g, by linarith⟩
  have av : (a : ℝ) = 11 + g := rfl
  let n : Range Bool → ℝ≥0 := fun i => if i = widespread then 20 else a
  have ha (k : Bool) : n (endemic k) = a := by cases k <;> rfl
  have hw : n widespread = 20 := by simp [n]
  have hpos (i : Range Bool) : 0 < (n i : ℝ) := by
    by_cases h : i = widespread
    · rw [h, hw]; norm_num
    · simp only [n, h, ↓reduceIte]; change 0 < 11 + g; linarith
  let x : LivingPopulation (Range Bool) := ⟨n, by
    rw [sum_ranges]; exact add_pos (add_pos (hpos _) (hpos _)) (hpos _)⟩
  let growth := (g - 3) / 20
  have hgrowth : 0 < growth := div_pos (sub_pos.mpr hg) (by norm_num)
  have he (k : Bool) : countDrift (channel r n) (endemic k) = growth * (n (endemic k) : ℝ) := by
    rw [(twoRegion_countDrift r n).1, ha, hw]
    norm_num [r, av, growth]
    nlinarith only [hsq]
  have hew : countDrift (channel r n) widespread = growth * (n widespread : ℝ) := by
    rw [(twoRegion_countDrift r n).2, ha, ha, hw]
    norm_num [r, av, growth]
    ring
  have eig (i : Range Bool) : countDrift (channel r n) i = growth * (n i : ℝ) := by
    have casesRange : ∀ i : Range Bool, i = endemic false ∨ i = endemic true ∨ i = widespread := by
      decide
    rcases casesRange i with h | h | h <;> rw [h]
    · exact he false
    · exact he true
    · exact hew
  refine ⟨x, fun i => div_pos (hpos i) x.property, ?_, ?_⟩
  · intro i
    rw [jacobian_dot]
    change (countDrift (channel r n) i - frequency x i * ∑ j, countDrift (channel r n) j) /
      total x = 0
    simp only [eig, ← Finset.mul_sum]
    change (growth * (n i : ℝ) - ((n i : ℝ) / total x) * (growth * total x)) / total x = 0
    field_simp [show total x ≠ 0 from x.property.ne']
    ring
  · intro i
    apply sub_pos.mp
    rw [← (count_moments _ _).1]
    exact (eig i).symm ▸ mul_pos hgrowth (hpos i)

end TwoRegions

end GeoSSE
