/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.PopulationGenetics.Selection
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerron
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Topology.Algebra.Monoid

/-!
# Fitness-class dynamics with mutation: Fisher's theorem with mutations

A population is divided into finitely many classes `i : ι` of sizes `P i`; the members of class
`i` give birth at rate `b i` and die at rate `d i`, so that the class has the Malthusian fitness
`m i = b i - d i` (`malthusianFitness`). A birth to a parent of class `j` produces an offspring of
class `i` with probability `f i j`. The class sizes then solve (Basener and Sanford 2018,
eq. (3.2))

  `P_i' = ∑ j, b j f i j P j - d i P i`

(`field`); `B_i^in = ∑ j, b j f i j P j` is the rate of births into class `i` (`birthsIn`) and
`B_i^out = b i P i` the rate at which the members of class `i` give birth (`birthsOut`). The
system is linear, `P' = W P` with `w i j = b j f i j - d i δ i j` (`fitnessClassMatrix`,
`field_eq_mulVec`). Mean fitness and fitness variance are those of
`MathlibExt.Biology.PopulationGenetics.Selection`, taken under the class frequencies
`P i / ∑ j, P j` (`frequency`).

## Main results

* `fundamental_theorem_with_mutations`: the fundamental theorem of natural selection with
  mutations (the source's Theorem 2): along a solution, at a time with `|P| = ∑ i, P i ≠ 0`,
  `m̄' = Var(m) + (1 / |P|) ∑ i, (B_i^in - B_i^out) (m_i - m̄)`; its no-mutation case
  `m̄' = Var(m)` (Fisher's theorem in its Malthusian form); the reading of the mutational term; an
  example in which mean fitness decreases; and, for `b ≥ 0`, `f ≥ 0` with `∑ i, f i j = 1` and
  `W` irreducible, the long-term behaviour of every solution from a nonnegative nonzero initial
  value: its composition converges to the Perron vector of `W`, and its mean fitness to the Perron
  root, which is its long-run growth rate.

## Conventions

Time is continuous and `b`, `d`, `m` are rates per individual per unit time; class sizes are real
numbers (the source's infinite-population reading of eq. (3.2)). These are not the
diffusion-scaled parameters of `Domains/Biology/README.md`. Reproduction is uniparental: each
birth has one parent, whose class determines the distribution of the offspring's class. The
kernel `f` is indexed offspring-first: `f i j` is the probability that a birth to a parent of
class `j` lands in class `i`, so that `∑ i, f i j = 1` for each parent class `j`.

## References

* W. F. Basener and J. C. Sanford, *The fundamental theorem of natural selection with
  mutations*, J. Math. Biol. 76 (2018), 1589–1622, doi:10.1007/s00285-017-1190-x: Section 3,
  eqs. (3.1)–(3.9) and Theorem 2, and Section 4 (analytic solutions).
-/

@[expose] public section

open Filter Topology
open scoped Matrix
open MathlibExt.Biology.PopulationGenetics.Selection (meanFitness fitnessVariance)
open MetaMathlibExt.Matrix (IsSupportIrreducible)

namespace Domains.Biology.PopulationGenetics.FitnessClassDynamics

variable {ι : Type*} [Fintype ι]

/-! ### The model -/

/-- The Malthusian fitness `m i = b i - d i` of class `i`: its birth rate minus its death rate,
the net intrinsic growth rate of the class (Basener and Sanford 2018, §3.1). Without mutation it is
the per-capita growth rate of the class (`field_noMutation`). -/
def malthusianFitness (b d : ι → ℝ) (i : ι) : ℝ := b i - d i

/-- The rate `B_i^in = ∑ j, b j f i j P j` at which individuals are born into class `i`, at class
sizes `P`, birth rates `b`, and the kernel `f` in which `f i j` is the probability that a birth to
a parent of class `j` produces an offspring of class `i` (Basener and Sanford 2018, eq. (3.4)). -/
def birthsIn (b : ι → ℝ) (f : ι → ι → ℝ) (P : ι → ℝ) (i : ι) : ℝ := ∑ j, b j * f i j * P j

/-- The rate `B_i^out = b i P i` at which the members of class `i` give birth, at class sizes `P`
and birth rates `b` (Basener and Sanford 2018, eq. (3.4)). -/
def birthsOut (b P : ι → ℝ) (i : ι) : ℝ := b i * P i

/-- The right-hand side `P_i' = ∑ j, b j f i j P j - d i P i` of the fitness-class equation
(Basener and Sanford 2018, eq. (3.2)), at class sizes `P`, birth rates `b`, death rates `d` and
the kernel `f` in which `f i j` is the probability that a birth to a parent of class `j` produces
an offspring of class `i`. -/
def field (b d : ι → ℝ) (f : ι → ι → ℝ) (P : ι → ℝ) (i : ι) : ℝ := birthsIn b f P i - d i * P i

/-- The class frequencies `P i / ∑ j, P j`, the composition `P / |P|` of a population with class
sizes `P` (`0` when `∑ j, P j = 0`). -/
noncomputable def frequency (P : ι → ℝ) (i : ι) : ℝ := P i / ∑ j, P j

/-- The mutational term `(1 / |P|) ∑ i, (B_i^in - B_i^out) (m_i - m̄)` of the fundamental
theorem with mutations (Basener and Sanford 2018, eq. (3.4)), at class sizes `P` with total size
`|P| = ∑ i, P i`, Malthusian fitnesses `m = b - d` and mean fitness `m̄` under the frequencies
`P / |P|` (`0` when `|P| = 0`). -/
noncomputable def mutationalTerm (b d : ι → ℝ) (f : ι → ι → ℝ) (P : ι → ℝ) : ℝ :=
  (∑ i, P i)⁻¹ * ∑ i, (birthsIn b f P i - birthsOut b P i) *
    (malthusianFitness b d i - meanFitness (frequency P) (malthusianFitness b d))

/-- The matrix `W` with entries `w i j = b j f i j - d i δ i j`, for birth rates `b`, death rates
`d` and the kernel `f` in which `f i j` is the probability that a birth to a parent of class `j`
produces an offspring of class `i`: the fitness-class equation reads `P' = W P`
(`field_eq_mulVec`; Basener and Sanford 2018, Section 4). -/
def fitnessClassMatrix [DecidableEq ι] (b d : ι → ℝ) (f : ι → ι → ℝ) : Matrix ι ι ℝ :=
  Matrix.of (fun i j => b j * f i j) - Matrix.diagonal d

variable {b d : ι → ℝ} {f : ι → ι → ℝ}

-- The equation is linear: `field b d f P = W P`.
theorem field_eq_mulVec [DecidableEq ι] (b d : ι → ℝ) (f : ι → ι → ℝ) (P : ι → ℝ) :
    field b d f P = fitnessClassMatrix b d f *ᵥ P := by
  funext i
  simp only [field, birthsIn, fitnessClassMatrix, Matrix.sub_mulVec, Pi.sub_apply,
    Matrix.mulVec_diagonal]
  simp [Matrix.mulVec, dotProduct]

-- Without mutation (`f i j = δ i j`), the equation is independent exponential growth
-- `P_i' = m_i P_i`.
theorem field_noMutation [DecidableEq ι] (b d : ι → ℝ) (P : ι → ℝ) (i : ι) :
    field b d (fun i j => if i = j then 1 else 0) P i = malthusianFitness b d i * P i := by
  simp [field, birthsIn, malthusianFitness]
  ring

-- Without mutation, births into a class are the births by its members.
theorem birthsIn_noMutation [DecidableEq ι] (b P : ι → ℝ) (i : ι) :
    birthsIn b (fun i j => if i = j then 1 else 0) P i = birthsOut b P i := by
  simp [birthsIn, birthsOut]

omit [Fintype ι] in
-- The off-diagonal entries of `W` are `b j f i j`.
theorem fitnessClassMatrix_apply_of_ne [DecidableEq ι] {i j : ι} (h : i ≠ j) :
    fitnessClassMatrix b d f i j = b j * f i j := by
  simp [fitnessClassMatrix, h]

-- When each column of `f` sums to `1`, the `j`-th column of `W` sums to `m_j`.
theorem sum_fitnessClassMatrix_apply [DecidableEq ι] (hf : ∀ j, ∑ i, f i j = 1) (j : ι) :
    ∑ i, fitnessClassMatrix b d f i j = malthusianFitness b d j := by
  simp only [fitnessClassMatrix, Matrix.sub_apply, Matrix.of_apply, Matrix.diagonal_apply,
    Finset.sum_sub_distrib, ← Finset.mul_sum, hf j, mul_one, malthusianFitness]
  simp

-- When each column of `f` sums to `1`, the net birth flux `B^in - B^out` sums to zero.
theorem sum_birthsIn_sub_birthsOut (hf : ∀ j, ∑ i, f i j = 1) (P : ι → ℝ) :
    ∑ i, (birthsIn b f P i - birthsOut b P i) = 0 := by
  simp only [birthsIn, birthsOut, Finset.sum_sub_distrib]
  rw [Finset.sum_comm]
  simp only [sub_eq_zero]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← Finset.sum_mul, ← Finset.mul_sum, hf j, mul_one]

-- Mean fitness under the class frequencies is `∑ i, P i m i / ∑ i, P i`.
theorem meanFitness_frequency (P m : ι → ℝ) :
    meanFitness (frequency P) m = (∑ i, P i * m i) / ∑ i, P i := by
  simp only [meanFitness, frequency, Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  ring

-- For `∑ i, P i ≠ 0`, the variance of fitness is `∑ i, P i m i ^ 2 / ∑ i, P i - m̄ ^ 2`.
theorem fitnessVariance_frequency (P m : ι → ℝ) (hS : ∑ i, P i ≠ 0) :
    fitnessVariance (frequency P) m =
      (∑ i, P i * m i ^ 2) / (∑ i, P i) - meanFitness (frequency P) m ^ 2 := by
  set c := meanFitness (frequency P) m
  have hp : ∑ i, frequency P i = 1 := by
    simp only [frequency, ← Finset.sum_div, div_self hS]
  have hc : ∑ i, frequency P i * m i = c := rfl
  calc fitnessVariance (frequency P) m
      = ∑ i, (frequency P i * m i ^ 2 - 2 * c * (frequency P i * m i) + c ^ 2 * frequency P i) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        ring
    _ = (∑ i, P i * m i ^ 2) / (∑ i, P i) - c ^ 2 := by
        rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.mul_sum,
          hp, hc]
        have : ∑ i, frequency P i * m i ^ 2 = (∑ i, P i * m i ^ 2) / ∑ i, P i := by
          simp only [frequency, Finset.sum_div]
          refine Finset.sum_congr rfl fun i _ => ?_
          ring
        rw [this]
        ring

-- The variance of fitness is nonnegative when all class sizes are.
theorem fitnessVariance_frequency_nonneg {P : ι → ℝ} (hP : ∀ i, 0 ≤ P i) (m : ι → ℝ) :
    0 ≤ fitnessVariance (frequency P) m :=
  Finset.sum_nonneg fun i _ => mul_nonneg
    (div_nonneg (hP i) (Finset.sum_nonneg fun j _ => hP j)) (sq_nonneg _)

-- The mutational term does not change when `m̄` is replaced by any constant `c`, as the net
-- flux sums to zero when each column of `f` sums to `1`.
theorem mutationalTerm_eq_of_sum_eq_one (hf : ∀ j, ∑ i, f i j = 1) (P : ι → ℝ) (c : ℝ) :
    mutationalTerm b d f P = (∑ i, P i)⁻¹ *
      ∑ i, (birthsIn b f P i - birthsOut b P i) * (malthusianFitness b d i - c) := by
  unfold mutationalTerm
  congr 1
  have h := sum_birthsIn_sub_birthsOut (b := b) hf P
  simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, h, zero_mul]

-- Without mutation the mutational term vanishes.
theorem mutationalTerm_noMutation [DecidableEq ι] (b d P : ι → ℝ) :
    mutationalTerm b d (fun i j => if i = j then 1 else 0) P = 0 := by
  simp [mutationalTerm, birthsIn_noMutation]

-- For `|P| > 0`: if mutation moves births toward below-average classes (net flux
-- `B^in - B^out ≥ 0` into every class with `m i < m̄` and `≤ 0` into every class with `m i > m̄`),
-- the mutational term is `≤ 0`, and `< 0` as soon as some class with `m i ≠ m̄` has nonzero net
-- flux.
theorem mutationalTerm_nonpos_and_neg {P : ι → ℝ} (hS : 0 < ∑ i, P i)
    (hlow : ∀ i, malthusianFitness b d i < meanFitness (frequency P) (malthusianFitness b d) →
      0 ≤ birthsIn b f P i - birthsOut b P i)
    (hhigh : ∀ i, meanFitness (frequency P) (malthusianFitness b d) < malthusianFitness b d i →
      birthsIn b f P i - birthsOut b P i ≤ 0) :
    mutationalTerm b d f P ≤ 0 ∧
      ((∃ i, birthsIn b f P i - birthsOut b P i ≠ 0 ∧
        malthusianFitness b d i ≠ meanFitness (frequency P) (malthusianFitness b d)) →
        mutationalTerm b d f P < 0) := by
  set m := malthusianFitness b d
  set c := meanFitness (frequency P) m
  set F := fun i => birthsIn b f P i - birthsOut b P i
  have hterm : ∀ i, F i * (m i - c) ≤ 0 := by
    intro i
    rcases lt_trichotomy (m i) c with h | h | h
    · exact mul_nonpos_of_nonneg_of_nonpos (hlow i h) (by linarith)
    · simp [h]
    · exact mul_nonpos_of_nonpos_of_nonneg (hhigh i h) (by linarith)
  have hinv : 0 < (∑ i, P i)⁻¹ := inv_pos.2 hS
  refine ⟨mul_nonpos_of_nonneg_of_nonpos hinv.le (Finset.sum_nonpos fun i _ => hterm i), ?_⟩
  rintro ⟨i, hFi, hmi⟩
  have hneg : F i * (m i - c) < 0 := by
    rcases lt_or_gt_of_ne hmi with h | h
    · exact mul_neg_of_pos_of_neg ((hlow i h).lt_of_ne' hFi) (by linarith)
    · exact mul_neg_of_neg_of_pos ((hhigh i h).lt_of_ne hFi) (by linarith)
  have hsum : ∑ j, F j * (m j - c) < 0 :=
    Finset.sum_neg' (fun j _ => hterm j) ⟨i, Finset.mem_univ _, hneg⟩
  exact mul_neg_of_pos_of_neg hinv hsum

/-! ### The fundamental theorem with mutations -/

-- The source's Theorem 2: along a solution, at a time `t` with `∑ i, P t i ≠ 0`,
-- `m̄' = Var(m) + (1 / |P|) ∑ i, (B_i^in - B_i^out) (m_i - m̄)`. No sign or normalization of
-- `b`, `d`, `f` is needed.
theorem hasDerivAt_meanFitness {P : ℝ → ι → ℝ} {t : ℝ} (hP : HasDerivAt P (field b d f (P t)) t)
    (hS : ∑ i, P t i ≠ 0) :
    HasDerivAt (fun s => meanFitness (frequency (P s)) (malthusianFitness b d))
      (fitnessVariance (frequency (P t)) (malthusianFitness b d) +
        mutationalTerm b d f (P t)) t := by
  set m := malthusianFitness b d
  have hcomp := hasDerivAt_pi.1 hP
  have hS' : HasDerivAt (fun s => ∑ i, P s i) (∑ i, field b d f (P t) i) t :=
    HasDerivAt.fun_sum fun i _ => hcomp i
  have hN' : HasDerivAt (fun s => ∑ i, P s i * m i) (∑ i, field b d f (P t) i * m i) t :=
    HasDerivAt.fun_sum fun i _ => (hcomp i).mul_const (m i)
  have hq := hN'.div hS' hS
  have heq : (fun s => meanFitness (frequency (P s)) m) =
      fun s => (∑ i, P s i * m i) / ∑ i, P s i := by
    funext s
    exact meanFitness_frequency (P s) m
  rw [heq]
  convert hq using 1
  set F := fun i => birthsIn b f (P t) i - birthsOut b (P t) i
  have hfield : ∀ i, field b d f (P t) i = F i + m i * P t i := by
    intro i
    simp only [F, field, birthsOut, m, malthusianFitness]
    ring
  set S := ∑ i, P t i
  set N := ∑ i, P t i * m i
  set Q := ∑ i, P t i * m i ^ 2
  set F1 := ∑ i, F i
  set Fm := ∑ i, F i * m i
  have hB : ∑ i, field b d f (P t) i = F1 + N := by
    simp only [hfield, Finset.sum_add_distrib, F1, N]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hA : ∑ i, field b d f (P t) i * m i = Fm + Q := by
    simp only [hfield, add_mul, Finset.sum_add_distrib, Fm, Q]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  have hmean : meanFitness (frequency (P t)) m = N / S := meanFitness_frequency (P t) m
  have hvar : fitnessVariance (frequency (P t)) m = Q / S - (N / S) ^ 2 := by
    rw [fitnessVariance_frequency (P t) m hS, hmean]
  have hmut : mutationalTerm b d f (P t) = S⁻¹ * (Fm - N / S * F1) := by
    have h1 : mutationalTerm b d f (P t) = S⁻¹ * ∑ i, F i * (m i - N / S) := by
      rw [mutationalTerm, meanFitness_frequency]
    rw [h1]
    congr 1
    simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, Fm, F1]
    ring
  rw [hvar, hmut, hB, hA]
  field_simp
  ring

-- The no-mutation case (Fisher's theorem in its Malthusian form): `m̄' = Var(m)`.
theorem hasDerivAt_meanFitness_noMutation [DecidableEq ι] {P : ℝ → ι → ℝ} {t : ℝ}
    (hP : HasDerivAt P (field b d (fun i j => if i = j then 1 else 0) (P t)) t)
    (hS : ∑ i, P t i ≠ 0) :
    HasDerivAt (fun s => meanFitness (frequency (P s)) (malthusianFitness b d))
      (fitnessVariance (frequency (P t)) (malthusianFitness b d)) t := by
  simpa [mutationalTerm_noMutation] using hasDerivAt_meanFitness hP hS

-- When each column of `f` sums to `1`, the total size grows at the per-capita rate `m̄`:
-- `|P|' = m̄ |P|` at a time with `|P| ≠ 0`.
theorem hasDerivAt_sum (hf : ∀ j, ∑ i, f i j = 1) {P : ℝ → ι → ℝ} {t : ℝ}
    (hP : HasDerivAt P (field b d f (P t)) t) (hS : ∑ i, P t i ≠ 0) :
    HasDerivAt (fun s => ∑ i, P s i)
      (meanFitness (frequency (P t)) (malthusianFitness b d) * ∑ i, P t i) t := by
  have hS' : HasDerivAt (fun s => ∑ i, P s i) (∑ i, field b d f (P t) i) t :=
    HasDerivAt.fun_sum fun i _ => hasDerivAt_pi.1 hP i
  convert hS' using 1
  rw [meanFitness_frequency, div_mul_cancel₀ _ hS]
  have h := sum_birthsIn_sub_birthsOut (b := b) hf (P t)
  simp only [field, birthsOut, malthusianFitness] at h ⊢
  have : ∑ i, (birthsIn b f (P t) i - d i * P t i) =
      ∑ i, (birthsIn b f (P t) i - b i * P t i) + ∑ i, P t i * (b i - d i) := by
    rw [← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  rw [this, h, zero_add]

/-! ### An example in which mean fitness decreases -/

-- Two classes of fitness `1` and `0`; every birth to the fit class produces an unfit offspring,
-- and nobody dies. From `P(0) = (1, 1)` the solution is `P(t) = (1, 1 + t)`, and the mean fitness
-- `1 / (2 + t)` decreases although the fitness variance is positive.
theorem exists_meanFitness_strictAntiOn :
    ∃ (b₀ d₀ : Fin 2 → ℝ) (f₀ : Fin 2 → Fin 2 → ℝ) (P₀ : ℝ → Fin 2 → ℝ),
      (∀ j, 0 ≤ b₀ j) ∧ (∀ i, 0 ≤ d₀ i) ∧ (∀ i j, 0 ≤ f₀ i j) ∧ (∀ j, ∑ i, f₀ i j = 1) ∧
      (∀ t, HasDerivAt P₀ (field b₀ d₀ f₀ (P₀ t)) t) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < P₀ t i) ∧
      StrictAntiOn (fun t => meanFitness (frequency (P₀ t)) (malthusianFitness b₀ d₀))
        (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → 0 < fitnessVariance (frequency (P₀ t)) (malthusianFitness b₀ d₀) := by
  refine ⟨![1, 0], ![0, 0], ![![0, 0], ![1, 1]], fun t => ![1, 1 + t], ?_, ?_, ?_, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro j; fin_cases j <;> simp
  · intro i; fin_cases i <;> simp
  · intro i j; fin_cases i <;> fin_cases j <;> simp
  · intro j; fin_cases j <;> simp [Fin.sum_univ_two]
  · intro t
    have h : HasDerivAt (fun s : ℝ => ![(1 : ℝ), 1 + s]) ![0, 1] t := by
      rw [hasDerivAt_pi]
      intro i
      fin_cases i
      · simpa using hasDerivAt_const t (1 : ℝ)
      · simpa using (hasDerivAt_id t).const_add (1 : ℝ)
    convert h using 1
    funext i
    fin_cases i <;> simp [field, birthsIn, Fin.sum_univ_two]
  · intro t ht i
    fin_cases i
    · simp
    · simp
      linarith
  · intro s hs t ht hst
    simp only [Set.mem_Ici] at hs ht
    have key : ∀ x : ℝ, meanFitness (frequency ![1, 1 + x])
        (malthusianFitness ![1, 0] ![0, 0]) = 1 / (2 + x) := by
      intro x
      rw [meanFitness_frequency]
      simp only [Fin.sum_univ_two, malthusianFitness, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      ring
    change meanFitness (frequency ![1, 1 + t]) (malthusianFitness ![1, 0] ![0, 0]) <
      meanFitness (frequency ![1, 1 + s]) (malthusianFitness ![1, 0] ![0, 0])
    rw [key, key]
    exact one_div_lt_one_div_of_lt (by linarith) (by linarith)
  · intro t ht
    have h2 : (0 : ℝ) < 2 + t := by linarith
    have hS : ∑ i, (![1, 1 + t] : Fin 2 → ℝ) i ≠ 0 := by
      simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val_fin_one]
      linarith
    change 0 < fitnessVariance (frequency ![1, 1 + t]) (malthusianFitness ![1, 0] ![0, 0])
    rw [fitnessVariance_frequency _ _ hS, meanFitness_frequency]
    simp only [Fin.sum_univ_two, malthusianFitness, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one]
    have : (1 * (1 - 0) ^ 2 + (1 + t) * (0 - 0) ^ 2) / (1 + (1 + t)) -
        ((1 * (1 - 0) + (1 + t) * (0 - 0)) / (1 + (1 + t))) ^ 2 = (1 + t) / (2 + t) ^ 2 := by
      field_simp
      ring
    rw [this]
    positivity

/-! ### Long-term behaviour -/

-- For `b, f ≥ 0` with `∑ i, f i j = 1` and `W` irreducible, a solution from a nonnegative nonzero
-- `P(0)` has composition tending to `v / |v|`, and mean fitness and `log |P(t)| / t` tending to
-- the Perron root `r`.
theorem tendsto_of_isSupportIrreducible [DecidableEq ι] [Nonempty ι] (hb : ∀ j, 0 ≤ b j)
    (hf0 : ∀ i j, 0 ≤ f i j) (hf : ∀ j, ∑ i, f i j = 1)
    (hirr : IsSupportIrreducible (fitnessClassMatrix b d f)) {r : ℝ} {v : ι → ℝ}
    (hv : ∀ i, 0 < v i) (hWv : fitnessClassMatrix b d f *ᵥ v = r • v) {P : ℝ → ι → ℝ}
    (hP : ∀ t, 0 ≤ t → HasDerivAt P (field b d f (P t)) t) (hP0 : ∀ i, 0 ≤ P 0 i)
    (hP0' : P 0 ≠ 0) :
    Tendsto (fun t => frequency (P t)) atTop (𝓝 (frequency v)) ∧
      Tendsto (fun t => meanFitness (frequency (P t)) (malthusianFitness b d)) atTop (𝓝 r) ∧
      Tendsto (fun t => Real.log (∑ i, P t i) / t) atTop (𝓝 r) := by
  have hW : ∀ i j, i ≠ j → 0 ≤ fitnessClassMatrix b d f i j := fun i j h => by
    rw [fitnessClassMatrix_apply_of_ne h]
    exact mul_nonneg (hb j) (hf0 i j)
  have hx : ∀ t, 0 ≤ t → HasDerivAt P (fitnessClassMatrix b d f *ᵥ P t) t := fun t ht => by
    rw [← field_eq_mulVec]
    exact hP t ht
  have hfreq : ∀ x : ι → ℝ, frequency x = (∑ i, x i)⁻¹ • x := fun x => by
    funext i
    simp [frequency, div_eq_inv_mul]
  have h1 : Tendsto (fun t => frequency (P t)) atTop (𝓝 (frequency v)) := by
    simp only [hfreq]
    exact hirr.tendsto_normalize hW hv hWv hx hP0 hP0'
  refine ⟨h1, ?_, hirr.tendsto_log_sum_div hW hv hWv hx hP0 hP0'⟩
  have hcont : Continuous fun p : ι → ℝ => meanFitness p (malthusianFitness b d) := by
    unfold meanFitness
    fun_prop
  have hlim := (hcont.tendsto _).comp h1
  have hsv : 0 < ∑ i, v i := Finset.sum_pos (fun i _ => hv i) Finset.univ_nonempty
  have hval : meanFitness (frequency v) (malthusianFitness b d) = r := by
    rw [meanFitness_frequency]
    have hmv : ∑ i, v i * malthusianFitness b d i = r * ∑ i, v i := by
      calc ∑ i, v i * malthusianFitness b d i
          = ∑ i, v i * ∑ k, fitnessClassMatrix b d f k i := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [sum_fitnessClassMatrix_apply hf]
        _ = ∑ k, (fitnessClassMatrix b d f *ᵥ v) k := by
            simp only [Matrix.mulVec, dotProduct, Finset.mul_sum]
            rw [Finset.sum_comm]
            exact Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun i _ => by ring
        _ = r * ∑ i, v i := by
            rw [hWv]
            simp [Finset.mul_sum]
    rw [hmv]
    field_simp
  rw [hval] at hlim
  exact hlim

/-- **Fundamental theorem of natural selection with mutations** (Basener and Sanford 2018,
Theorem 2; item 8 states, for irreducible `W` and nonnegative nonzero initial data, the long-term
behaviour that their Section 4 asserts without hypotheses). Let `ι` be a nonempty finite set of
classes, `b` and `d` real birth and death rates, `f i j` real numbers, read as the probability that
a birth to a parent of class `j` produces an offspring of class `i`, and `m = b - d` the Malthusian
fitnesses; no sign or normalization of `b`, `d` or `f` is assumed except where an item states one.
Write `P' = F(P)` for the fitness-class equation `P_i' = ∑ j, b j f i j P j - d i P i` (`field`),
`B_i^in = ∑ j, b j f i j P j` and `B_i^out = b i P i` for the rates of births into class `i` and by
its members, `|P| = ∑ i, P i`, `m̄` and `Var(m)` for the mean and the variance of `m` under the
frequencies `P / |P|`, and `W` for the matrix with entries `w i j = b j f i j - d i δ i j`.

1. The equation is `P' = W P`; without mutation (`f i j = δ i j`) it is `P_i' = m_i P_i`,
   independent exponential growth.
2. (Theorem 2) Let `P : ℝ → (ι → ℝ)` have the derivative `F(P(t))` at a time `t` with
   `|P(t)| ≠ 0`. Then `m̄(P(·))` has the derivative
   `Var(m) + (1 / |P|) ∑ i, (B_i^in - B_i^out) (m_i - m̄)` at `t`, all evaluated at `P(t)`.
   This needs no sign or normalization of `b`, `d` or `f`.
3. Without mutation the mutational term vanishes at every `P`, and the hypotheses of item 2 give
   the derivative `Var(m)`: Fisher's fundamental theorem in its Malthusian form.
4. If `∑ i, f i j = 1` for every `j`, the net birth flux `B^in - B^out` sums to zero over the
   classes, so the mutational term `(1 / |P|) ∑ i, (B_i^in - B_i^out) (m_i - m̄)` is the same with
   `m̄` replaced by any constant `c`; in this sense it is a covariance over the classes between the
   net birth flux into a class and the class's fitness deviation.
5. `Var(m) ≥ 0` whenever every `P i ≥ 0`.
6. Let `|P| > 0`. If mutation moves births toward below-average classes, in that
   `B_i^in - B_i^out ≥ 0` for every class with `m_i < m̄` and `≤ 0` for every class with
   `m_i > m̄`, the mutational term is `≤ 0`, and `< 0` when some class with `m_i ≠ m̄` has
   `B_i^in ≠ B_i^out`.
7. Mean fitness can decrease although `Var(m) > 0`: there are two-class data `b, d ≥ 0`, `f ≥ 0`
   with `∑ i, f i j = 1` and a solution `P`, positive on `[0, ∞)`, whose mean fitness is strictly
   decreasing on `[0, ∞)` while its fitness variance is positive there. For instance
   (`exists_meanFitness_strictAntiOn`), `b = (1, 0)`, `d = (0, 0)`, `f 1 0 = f 1 1 = 1` and
   `f 0 0 = f 0 1 = 0`: every birth produces a class-`1` offspring, and `P(t) = (1, 1 + t)` has
   mean fitness `1 / (2 + t)`.
8. Long-term behaviour. Let `b ≥ 0`, `f ≥ 0` and `∑ i, f i j = 1` for every `j`. Then:
   - the off-diagonal entries of `W` are nonnegative;
   - the total size grows at the per-capita rate `m̄`: if `P` has the derivative `F(P(t))` at a
     time `t` with `|P(t)| ≠ 0`, then `|P|` has the derivative `m̄ |P|` at `t`;
   - if `W` is irreducible, in that its off-diagonal support is strongly connected
     (`IsSupportIrreducible`), there are `λ ∈ ℝ` and `v` with positive entries such that
     `W v = λ v`, `λ` is a simple root of the characteristic polynomial of `W`, every other
     complex eigenvalue `μ` of `W` has `Re μ < λ`, and every `P : ℝ → (ι → ℝ)` with the
     derivative `F(P(t))` at every `t ≥ 0`, whose initial value `P(0)` is nonnegative and
     nonzero, satisfies, as `t → ∞`, `P(t) / |P(t)| → v / |v|`, `m̄(P(t)) → λ`, and
     `log |P(t)| / t → λ`: `λ` is the long-run growth rate of the population. -/
theorem fundamental_theorem_with_mutations [DecidableEq ι] [Nonempty ι] (b d : ι → ℝ)
    (f : ι → ι → ℝ) :
    (∀ P : ι → ℝ, field b d f P = fitnessClassMatrix b d f *ᵥ P) ∧
    (∀ (P : ι → ℝ) (i : ι), field b d (fun i j => if i = j then 1 else 0) P i =
      malthusianFitness b d i * P i) ∧
    (∀ (P : ℝ → ι → ℝ) (t : ℝ), HasDerivAt P (field b d f (P t)) t → ∑ i, P t i ≠ 0 →
      HasDerivAt (fun s => meanFitness (frequency (P s)) (malthusianFitness b d))
        (fitnessVariance (frequency (P t)) (malthusianFitness b d) +
          mutationalTerm b d f (P t)) t) ∧
    ((∀ P : ι → ℝ, mutationalTerm b d (fun i j => if i = j then 1 else 0) P = 0) ∧
      ∀ (P : ℝ → ι → ℝ) (t : ℝ),
        HasDerivAt P (field b d (fun i j => if i = j then 1 else 0) (P t)) t → ∑ i, P t i ≠ 0 →
        HasDerivAt (fun s => meanFitness (frequency (P s)) (malthusianFitness b d))
          (fitnessVariance (frequency (P t)) (malthusianFitness b d)) t) ∧
    ((∀ j, ∑ i, f i j = 1) → ∀ P : ι → ℝ,
      ∑ i, (birthsIn b f P i - birthsOut b P i) = 0 ∧
      ∀ c : ℝ, mutationalTerm b d f P = (∑ i, P i)⁻¹ *
        ∑ i, (birthsIn b f P i - birthsOut b P i) * (malthusianFitness b d i - c)) ∧
    (∀ P : ι → ℝ, (∀ i, 0 ≤ P i) → 0 ≤ fitnessVariance (frequency P) (malthusianFitness b d)) ∧
    (∀ P : ι → ℝ, 0 < ∑ i, P i →
      (∀ i, malthusianFitness b d i < meanFitness (frequency P) (malthusianFitness b d) →
        0 ≤ birthsIn b f P i - birthsOut b P i) →
      (∀ i, meanFitness (frequency P) (malthusianFitness b d) < malthusianFitness b d i →
        birthsIn b f P i - birthsOut b P i ≤ 0) →
      mutationalTerm b d f P ≤ 0 ∧
        ((∃ i, birthsIn b f P i - birthsOut b P i ≠ 0 ∧
          malthusianFitness b d i ≠ meanFitness (frequency P) (malthusianFitness b d)) →
          mutationalTerm b d f P < 0)) ∧
    (∃ (b₀ d₀ : Fin 2 → ℝ) (f₀ : Fin 2 → Fin 2 → ℝ) (P₀ : ℝ → Fin 2 → ℝ),
      (∀ j, 0 ≤ b₀ j) ∧ (∀ i, 0 ≤ d₀ i) ∧ (∀ i j, 0 ≤ f₀ i j) ∧ (∀ j, ∑ i, f₀ i j = 1) ∧
      (∀ t, HasDerivAt P₀ (field b₀ d₀ f₀ (P₀ t)) t) ∧ (∀ t, 0 ≤ t → ∀ i, 0 < P₀ t i) ∧
      StrictAntiOn (fun t => meanFitness (frequency (P₀ t)) (malthusianFitness b₀ d₀))
        (Set.Ici 0) ∧
      ∀ t, 0 ≤ t → 0 < fitnessVariance (frequency (P₀ t)) (malthusianFitness b₀ d₀)) ∧
    ((∀ j, 0 ≤ b j) → (∀ i j, 0 ≤ f i j) → (∀ j, ∑ i, f i j = 1) →
      (∀ i j, i ≠ j → 0 ≤ fitnessClassMatrix b d f i j) ∧
      (∀ (P : ℝ → ι → ℝ) (t : ℝ), HasDerivAt P (field b d f (P t)) t → ∑ i, P t i ≠ 0 →
        HasDerivAt (fun s => ∑ i, P s i)
          (meanFitness (frequency (P t)) (malthusianFitness b d) * ∑ i, P t i) t) ∧
      (IsSupportIrreducible (fitnessClassMatrix b d f) →
        ∃ (lam : ℝ) (v : ι → ℝ), (∀ i, 0 < v i) ∧ fitnessClassMatrix b d f *ᵥ v = lam • v ∧
          (fitnessClassMatrix b d f).charpoly.rootMultiplicity lam = 1 ∧
          (∀ μ ∈ spectrum ℂ ((fitnessClassMatrix b d f).map (algebraMap ℝ ℂ)),
            μ ≠ lam → μ.re < lam) ∧
          ∀ P : ℝ → ι → ℝ, (∀ t, 0 ≤ t → HasDerivAt P (field b d f (P t)) t) →
            (∀ i, 0 ≤ P 0 i) → P 0 ≠ 0 →
            Tendsto (fun t => frequency (P t)) atTop (𝓝 (frequency v)) ∧
            Tendsto (fun t => meanFitness (frequency (P t)) (malthusianFitness b d)) atTop
              (𝓝 lam) ∧
            Tendsto (fun t => Real.log (∑ i, P t i) / t) atTop (𝓝 lam))) := by
  refine ⟨field_eq_mulVec b d f, field_noMutation b d,
    fun P t hP hS => hasDerivAt_meanFitness hP hS,
    ⟨mutationalTerm_noMutation b d, fun P t hP hS => hasDerivAt_meanFitness_noMutation hP hS⟩,
    fun hf P => ⟨sum_birthsIn_sub_birthsOut hf P, mutationalTerm_eq_of_sum_eq_one hf P⟩,
    fun P hP => fitnessVariance_frequency_nonneg hP _,
    fun P hS hlow hhigh => mutationalTerm_nonpos_and_neg hS hlow hhigh,
    exists_meanFitness_strictAntiOn, fun hb hf0 hf => ⟨?_, ?_, ?_⟩⟩
  · intro i j h
    rw [fitnessClassMatrix_apply_of_ne h]
    exact mul_nonneg (hb j) (hf0 i j)
  · exact fun P t hP hS => hasDerivAt_sum hf hP hS
  · intro hirr
    have hW : ∀ i j, i ≠ j → 0 ≤ fitnessClassMatrix b d f i j := fun i j h => by
      rw [fitnessClassMatrix_apply_of_ne h]
      exact mul_nonneg (hb j) (hf0 i j)
    obtain ⟨lam, u, v, hu, hv, hWv, huW⟩ := hirr.exists_perron hW
    exact ⟨lam, v, hv, hWv, hirr.rootMultiplicity_charpoly_eq_one hW hu hv hWv huW,
      fun μ hμ hne => hirr.re_lt_of_mem_spectrum hW hu huW hμ hne,
      fun P hP hP0 hP0' => tendsto_of_isSupportIrreducible hb hf0 hf hirr hv hWv hP hP0 hP0'⟩

end Domains.Biology.PopulationGenetics.FitnessClassDynamics
