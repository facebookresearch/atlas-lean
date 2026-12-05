/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma
public import MathlibExt.LinearAlgebra.Matrix.MetzlerPerronSimplex
public import Mathlib.Analysis.Normed.Lp.lpSpace
import MathlibExt.Analysis.ODE.DiscreteDelay
import MathlibExt.Analysis.ODE.ScalarLinearUniqueness
import MathlibExt.MeasureTheory.Function.ScheffeLemma
import MathlibExt.Probability.BinomialPoissonLimit
import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.ODE.Gronwall
import Mathlib.Analysis.Calculus.Deriv.Prod
import MathlibExt.Analysis.ODE.InvariantRegions

/-!
# Long-genome limit of Eigen's quasispecies model

Genotypes are sequences of length `ℓ` over an alphabet of `κ` letters; class `k ∈ {0, …, ℓ}`
collects the genotypes at Hamming distance `k` from a master sequence, and `f(k)` is the fitness
of class `k`. Each site mutates with probability `q` per replication, into one of the other
`κ - 1` letters chosen uniformly. For `κ ≥ 2` and `0 ≤ q ≤ 1`, a class-`i` parent then has a
class-`k` offspring with probability `M(i, k) = P(i - B + C = k)`, for independent
`B ∼ Bin(i, q/(κ-1))` and `C ∼ Bin(ℓ - i, q)`; `mutationMatrix` is this convolution of the two
binomial laws, written for every real `q`. Eigen's system for the class frequencies `x` is
`xₖ' = ∑ᵢ xᵢ f(i) M(i, k) - xₖ ∑ᵢ xᵢ f(i)`, the replicator–mutator equation
(`Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma.replicatorMutatorField`) with the
constant fitnesses `f`, and its deterministic Moran version is
`xₖ ↦ ∑ᵢ xᵢ f(i) M(i, k) / ∑ᵢ xᵢ f(i)`.

In the regime `ℓ → ∞`, `q → 0`, `ℓ q → a`, back mutations vanish and forward mutations become
Poisson(`a`) (`tendsto_mutationMatrix`). For fitnesses `f : ℕ → ℝ` whose restrictions to
`{0, …, ℓ}` are the finite ones,
the infinite class system is `yₖ' = ∑_{i ≤ k} yᵢ f(i) e^{-a} a^{k-i}/(k-i)! - yₖ ∑ᵢ yᵢ f(i)`
(`infiniteField`), with solutions `y : ℝ → ℓ¹` (`IsInfiniteSolution`); its deterministic Moran
version is `yₖ ↦ ∑_{i ≤ k} yᵢ f(i) e^{-a} a^{k-i}/(k-i)! / ∑ᵢ yᵢ f(i)`. The index set `I(f)`
(`recordSet`) consists of the `i` with `f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`.

## Main results

* `eigen_finite_model`: for `κ ≥ 2`, `0 < q < 1` and positive fitnesses, `W = diag(f) M` has
  positive entries, Eigen's field has exactly one zero `x*` with nonnegative entries summing to
  one, `x*` is the normalized left Perron vector of `W`, its mean fitness is the Perron root of
  `W`, and every solution started at such a vector converges to `x*`.
* `eigen_q_zero`: for `q = 0`, `M` is the identity and every vertex of the simplex is a zero of
  Eigen's field; so for `ℓ ≥ 1` the zero in the simplex is not unique and no point attracts every
  solution started in the simplex.
* `moran_finite_model`: for `κ ≥ 2`, `0 < q < 1` and positive fitnesses, the fixed points of the
  deterministic Moran map in the simplex are the zeros of Eigen's field, and its orbits from the
  simplex converge to `x*`.
* `tendsto_mutationMatrix`: for `κ ≥ 2` and `a ≥ 0`, in the regime `ℓₙ → ∞`, `qₙ ∈ [0, 1]`,
  `qₙ → 0`, `ℓₙ qₙ → a`, the entries `M(i, k)`, `i ≤ k`, converge to the Poisson weights
  `e^{-a} a^{k-i}/(k-i)!`, and the entries `M(i, k)`, `k < i ≤ ℓₙ`, tend to `0` uniformly in `i`.
* `existsUnique_isStationaryProb`: for `a ≥ 0` and positive fitnesses with `f(k) → 1`, every
  `i ∈ I(f)` has exactly one stationary probability vector `ρⁱ` of the infinite system with
  `ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`.
* `isStationaryProb_leading`: for `a > 0` and positive fitnesses with `f(k) → 1`, the leading
  index `i` of a stationary probability vector has `f(j) < f(i)` for all `j > i` and
  `f(i) e^{-a} ≥ 1`, so `i ∈ I(f)` when `f(i) e^{-a} ≠ 1`.
* `exists_recordSet_equiv_isStationaryProb`: for `a > 0` and positive fitnesses with `f(k) → 1`
  such that `f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all `j > i`, the stationary
  probability vectors are the `ρⁱ`, `i ∈ I(f)`, in bijection with `I(f)`. Dalmau's
  Proposition 2.2 states this count without the condition on `f(i) e^{-a}`; the condition
  corrects it.
* `moran_fixed_iff_isStationaryProb`: for positive fitnesses with `f(k) → 1`, the probability
  vectors fixed by the infinite deterministic Moran map are the stationary probability vectors.
* `isInfiniteSolution_mem_E`: for `a ≥ 0` and positive fitnesses with `f(k) → 1`, the set `E` of
  probability vectors is positively invariant for the infinite system.
* `tendstoUniformlyOn_eigen_trajectory`: for `κ ≥ 2`, `a ≥ 0` and positive fitnesses with
  `f(k) → 1`, in the regime `ℓₙ → ∞`, `qₙ ∈ (0, 1)`, `qₙ → 0`, `ℓₙ qₙ → a`, solutions of Eigen's
  system started in the simplex converge coordinatewise, uniformly on every bounded time interval,
  to the solution of the infinite system started in `E`, when their initial values converge
  coordinatewise.
* `tendsto_moran_trajectory`: under the same hypotheses, the deterministic Moran iterates converge
  coordinatewise, generation by generation.
* `tendsto_eigen_stationary`: for `κ ≥ 2`, `a > 0` and positive fitnesses with `f(k) < f(0)` for
  `k ≥ 1` and `f(k) → 1`, in the same regime, the zeros `x*` of Eigen's field in the simplex
  converge coordinatewise to `0` if `f(0) e^{-a} < 1` and to `ρ⁰` if `f(0) e^{-a} > 1` (Eigen's
  error threshold). By `moran_finite_model` these are also the fixed points of the deterministic
  Moran map.

The comparison of trajectories corrects a step of Dalmau's proof of Theorem 3.2 (Section 5).
There `δ` is chosen after constants that grow with the number `n ≥ N(δ)` of classes compared.
Here the mean-fitness term is bounded once using `∑ₖ yₖ(t) ≤ 1`, so that the Grönwall rate
`3B + 1`, with `|f| ≤ B`, does not depend on the number of classes compared.

## Not proved here

* The boundary case `f(0) e^{-a} = 1` of the error threshold, which Dalmau's Theorem 3.3 puts in
  the first case. There the limit equations can have a stationary probability vector with
  `ρ₀ > 0` (as for `a = 1`, `f(0) = e` and `f(k) = k / (k + 3)` for `k ≥ 1`, where the stationary
  recursion has a summable solution), and the source's argument does not settle the limit.
* The basins theorem of the infinite system (Dalmau, Theorem 3.1) and its deterministic Moran
  analogue, which `WantedExt.Biology.Dynamics.QuasispeciesLongGenomeWanted` states; its last
  clause (convergence to `0` outside every basin) has the extra hypothesis that
  `f(i) e^{-a} ≠ 1` for every `i` with `f(j) < f(i)` for all `j > i`. Dalmau states that clause
  without the condition; the condition corrects it.

## References

* J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1 (2017),
  published in Bull. Math. Biol. 80 (2018) 1689–1712; with the numbering of the arXiv version:
  Section 2 (the models and Propositions 2.1–2.2), Theorems 3.2 and 3.3 with their proofs in
  Sections 5–6, and the sentence after Theorem 3.3 on the discrete-time models.
-/

@[expose] public section

open Filter Topology
open scoped Matrix lp
open Domains.Biology.Dynamics.ReplicatorMutatorSocialDilemma (replicatorMutatorField)
open MathlibExt.Biology.Dynamics.Replicator (meanFitness)

namespace Domains.Biology.Dynamics.QuasispeciesLongGenome

/-! ### The finite model -/

/-- **Class mutation matrix of Eigen's quasispecies model.** For an alphabet size `κ`, a genome
length `ℓ` and a real `q`, put `p = q / (κ - 1)`, with `q / 0` read as `0`. The entry for classes
`i, k ∈ {0, …, ℓ}` is `M(i, k) = ∑ C(i, b) pᵇ (1 - p)^(i - b) C(ℓ - i, c) qᶜ (1 - q)^(ℓ - i - c)`,
the sum over the pairs `0 ≤ b ≤ i`, `0 ≤ c ≤ ℓ - i` with `i - b + c = k`.

Dalmau (2017), Section 2, defines `M(i, k) = P(i - Bin(i, q/(κ-1)) + Bin(ℓ - i, q) = k)`, with
independent binomial laws, for an alphabet of `κ` letters, mutations that replace a letter by one
of the `κ - 1` others, and `q ∈ (0, 1)`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2. -/
noncomputable def mutationMatrix (κ ℓ : ℕ) (q : ℝ) : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ :=
  Matrix.of fun i k => ∑ b ∈ Finset.range ((i : ℕ) + 1), ∑ c ∈ Finset.range (ℓ - i + 1),
    if (i : ℕ) - b + c = k then
      ((i : ℕ).choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ ((i : ℕ) - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c))
    else 0

variable {κ ℓ : ℕ} {q : ℝ}

-- The binomial weights `C(n, b) pᵇ (1 - p)^(n - b)` sum to one, for every real `p`.
private theorem sum_binomial_weights (n : ℕ) (p : ℝ) :
    ∑ b ∈ Finset.range (n + 1), (n.choose b * p ^ b * (1 - p) ^ (n - b) : ℝ) = 1 := by
  calc ∑ b ∈ Finset.range (n + 1), (n.choose b * p ^ b * (1 - p) ^ (n - b) : ℝ)
      = ∑ b ∈ Finset.range (n + 1), p ^ b * (1 - p) ^ (n - b) * n.choose b :=
        Finset.sum_congr rfl fun b _ => by ring
    _ = (p + (1 - p)) ^ n := (add_pow _ _ _).symm
    _ = 1 := by rw [add_sub_cancel, one_pow]

-- Rows of the class mutation matrix sum to one, for all real parameters.
private theorem sum_mutationMatrix (κ ℓ : ℕ) (q : ℝ) (i : Fin (ℓ + 1)) :
    ∑ k, mutationMatrix κ ℓ q i k = 1 := by
  set p : ℝ := q / ((κ : ℝ) - 1)
  simp only [mutationMatrix, Matrix.of_apply]
  rw [Finset.sum_comm]
  have hinner : ∀ b ∈ Finset.range ((i : ℕ) + 1),
      ∑ k : Fin (ℓ + 1), ∑ c ∈ Finset.range (ℓ - i + 1),
        (if (i : ℕ) - b + c = k then
          ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
            ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) else 0) =
      ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
        ∑ c ∈ Finset.range (ℓ - i + 1), ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) := by
    intro b hb
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Fin.sum_univ_eq_sum_range (fun k => if (i : ℕ) - b + c = k then
      ((i : ℕ).choose b * p ^ b * (1 - p) ^ ((i : ℕ) - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) else 0), Finset.sum_ite_eq]
    have hlt : (i : ℕ) - b + c ∈ Finset.range (ℓ + 1) := by
      have := Finset.mem_range.1 hb
      have := Finset.mem_range.1 hc
      have := i.isLt
      rw [Finset.mem_range]
      omega
    simp only [hlt, ↓reduceIte]
  rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, sum_binomial_weights, sum_binomial_weights,
    one_mul]

-- Every summand of a mutation matrix entry is nonnegative for `κ ≥ 2` and `0 ≤ q ≤ 1`.
private theorem mutation_term_nonneg (hκ : 2 ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i b c : ℕ) :
    0 ≤ ((i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) : ℝ) := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hp0 : 0 ≤ q / ((κ : ℝ) - 1) := div_nonneg hq0 (by linarith)
  have hp1 : q / ((κ : ℝ) - 1) ≤ 1 := by
    rw [div_le_one (by linarith)]
    linarith
  have h1 : 0 ≤ 1 - q / ((κ : ℝ) - 1) := by linarith
  have h2 : 0 ≤ 1 - q := by linarith
  positivity


-- Every summand of an entry with `b ≤ i` and `c ≤ ℓ - i` is positive for `κ ≥ 2`, `0 < q < 1`.
private theorem mutation_term_pos (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {i b c : ℕ}
    (hb : b ≤ i) (hc : c ≤ ℓ - i) :
    0 < ((i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) : ℝ) := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hp0 : 0 < q / ((κ : ℝ) - 1) := div_pos hq0 (by linarith)
  have hp1 : q / ((κ : ℝ) - 1) < 1 := by
    rw [div_lt_one (by linarith)]
    linarith
  have h1 : 0 < 1 - q / ((κ : ℝ) - 1) := by linarith
  have h2 : 0 < 1 - q := by linarith
  have hcb : (0 : ℝ) < i.choose b := by exact_mod_cast Nat.choose_pos hb
  have hcc : (0 : ℝ) < (ℓ - i).choose c := by exact_mod_cast Nat.choose_pos hc
  positivity

-- For `κ ≥ 2` and `0 < q < 1` every entry of the class mutation matrix is positive.
private theorem mutationMatrix_pos (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1)
    (i k : Fin (ℓ + 1)) : 0 < mutationMatrix κ ℓ q i k := by
  obtain ⟨b, c, hb, hc, hbc⟩ : ∃ b c : ℕ, b ≤ i ∧ c ≤ ℓ - i ∧ (i : ℕ) - b + c = k := by
    have := k.isLt
    have := i.isLt
    by_cases h : (k : ℕ) ≤ i
    · exact ⟨i - k, 0, Nat.sub_le _ _, Nat.zero_le _, by omega⟩
    · exact ⟨0, k - i, Nat.zero_le _, by omega, by omega⟩
  have hnn : ∀ b' c' : ℕ, 0 ≤ (if (i : ℕ) - b' + c' = k then
      (((i : ℕ).choose b' * (q / ((κ : ℝ) - 1)) ^ b' * (1 - q / ((κ : ℝ) - 1)) ^ ((i : ℕ) - b')) *
        ((ℓ - i).choose c' * q ^ c' * (1 - q) ^ (ℓ - i - c')) : ℝ) else 0) := by
    intro b' c'
    split_ifs
    · exact mutation_term_nonneg hκ hq0.le hq1.le _ _ _
    · exact le_rfl
  simp only [mutationMatrix, Matrix.of_apply]
  refine Finset.sum_pos' (fun b' _ => Finset.sum_nonneg fun c' _ => hnn b' c')
    ⟨b, Finset.mem_range.2 (by omega), ?_⟩
  refine Finset.sum_pos' (fun c' _ => hnn b c') ⟨c, Finset.mem_range.2 (by omega), ?_⟩
  simp only [hbc, ↓reduceIte]
  exact mutation_term_pos hκ hq0 hq1 hb hc

-- Without mutation (`q = 0`) the class mutation matrix is the identity.
private theorem mutationMatrix_zero (κ ℓ : ℕ) : mutationMatrix κ ℓ 0 = 1 := by
  ext i k
  simp only [mutationMatrix, Matrix.of_apply, zero_div, Matrix.one_apply]
  rw [Finset.sum_eq_single 0, Finset.sum_eq_single 0]
  · simp [Fin.ext_iff]
  · intro c _ hc
    simp [hc]
  · simp
  · intro b _ hb
    refine Finset.sum_eq_zero fun c _ => ?_
    simp [hb]
  · simp

-- When the rows of `M` sum to one, `∑ₖ (xᵀ diag(f) M)ₖ = ∑ᵢ xᵢ f(i)`.
private theorem sum_vecMul_diagonal_mul {f : Fin (ℓ + 1) → ℝ}
    {M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ} (hM : ∀ i, ∑ k, M i k = 1)
    (x : Fin (ℓ + 1) → ℝ) : ∑ k, (x ᵥ* (Matrix.diagonal f * M)) k = ∑ i, x i * f i := by
  simp only [Matrix.vecMul, dotProduct, Matrix.diagonal_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← mul_one (x i * f i), ← hM i, Finset.mul_sum]
  exact Finset.sum_congr rfl fun k _ => by ring

-- When the rows of `M` sum to one, the replicator–mutator field with the constant fitnesses `f`
-- (Eigen's field) is the normalized linear flow of `W = diag(f) M`.
private theorem replicatorMutatorField_eq_vecMul_sub {f : Fin (ℓ + 1) → ℝ}
    {M : Matrix (Fin (ℓ + 1)) (Fin (ℓ + 1)) ℝ} (hM : ∀ i, ∑ k, M i k = 1)
    (x : Fin (ℓ + 1) → ℝ) :
    replicatorMutatorField (fun _ => f) M x = x ᵥ* (Matrix.diagonal f * M) -
      (∑ k, (x ᵥ* (Matrix.diagonal f * M)) k) • x := by
  rw [sum_vecMul_diagonal_mul hM]
  funext k
  simp only [replicatorMutatorField, meanFitness, Pi.sub_apply, Pi.smul_apply, smul_eq_mul,
    Matrix.vecMul, dotProduct,
    Matrix.diagonal_mul]
  ring_nf

-- The Perron data of `W = diag(f) M` for `κ ≥ 2`, `0 < q < 1` and positive fitnesses.
private theorem exists_perron_fitnessMatrix (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1)
    {f : Fin (ℓ + 1) → ℝ} (hf : ∀ i, 0 < f i) :
    (∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k) ∧
    ∃ (r : ℝ) (u : Fin (ℓ + 1) → ℝ), (∀ i, 0 < u i) ∧
      u ᵥ* (Matrix.diagonal f * mutationMatrix κ ℓ q) = r • u := by
  have hWpos : ∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k := fun i k => by
    rw [Matrix.diagonal_mul]
    exact mul_pos (hf i) (mutationMatrix_pos hκ hq0 hq1 i k)
  obtain ⟨r, u, -, hu, -, -, huW⟩ :=
    (MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero
      fun i j _ => (hWpos i j).ne').exists_perron
      fun i j _ => (hWpos i j).le
  exact ⟨hWpos, r, u, hu, huW⟩

/-- **Eigen's finite quasispecies model.** Let `κ ≥ 2`, `0 < q < 1` and let `f` be positive
fitnesses on the classes `{0, …, ℓ}`; let `M` be the class mutation matrix and `W = diag(f) M`,
so `W(i, k) = f(i) M(i, k)`. Then every entry of `W` is positive, and there is a vector `x*`
such that:
* `x*` has nonnegative entries summing to one and is a zero of Eigen's vector field
  `x ↦ (∑ᵢ xᵢ f(i) M(i, k) - xₖ ∑ᵢ xᵢ f(i))ₖ`, and it is the only such vector;
* `x*` has positive entries and is a left eigenvector of `W` for the mean fitness
  `φ* = ∑ᵢ x*ᵢ f(i)`, and `φ*` is the Perron root of `W`: a complex eigenvalue of `W` with
  `|μ| ≤ φ*` for every complex eigenvalue `μ` of `W`;
* every `x : ℝ → ℝ^{ℓ+1}` with `x'(t)` equal to Eigen's vector field at `x(t)` for every
  `t ≥ 0`, whose initial value has nonnegative entries summing to one, satisfies `x(t) → x*` as
  `t → ∞`.

Dalmau (2017), Proposition 2.1 and the remark after it, states this under Assumption (A1),
`f(0) > f(k)` for `k ≥ 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, Proposition 2.1 and the remark after it. -/
theorem eigen_finite_model (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {f : Fin (ℓ + 1) → ℝ}
    (hf : ∀ i, 0 < f i) :
    (∀ i k, 0 < (Matrix.diagonal f * mutationMatrix κ ℓ q) i k) ∧
    ∃ xs : Fin (ℓ + 1) → ℝ,
      ((∀ i, 0 ≤ xs i) ∧ ∑ i, xs i = 1 ∧
        replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) xs = 0) ∧
      (∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
        replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) y = 0 → y = xs) ∧
      (∀ i, 0 < xs i) ∧
      xs ᵥ* (Matrix.diagonal f * mutationMatrix κ ℓ q) = (∑ i, xs i * f i) • xs ∧
      ((∑ i, xs i * f i : ℝ) : ℂ) ∈
        spectrum ℂ ((Matrix.diagonal f * mutationMatrix κ ℓ q).map (algebraMap ℝ ℂ)) ∧
      (∀ μ ∈ spectrum ℂ ((Matrix.diagonal f * mutationMatrix κ ℓ q).map (algebraMap ℝ ℂ)),
        ‖μ‖ ≤ ∑ i, xs i * f i) ∧
      ∀ x : ℝ → Fin (ℓ + 1) → ℝ,
        (∀ t, 0 ≤ t →
          HasDerivAt x (replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) (x t)) t) →
        (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs) := by
  classical
  set W := Matrix.diagonal f * mutationMatrix κ ℓ q with hW_def
  obtain ⟨hWpos, r, u, hu, huW⟩ := exists_perron_fitnessMatrix hκ hq0 hq1 hf
  have hirr := MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero
    fun i j _ => (hWpos i j).ne'
  have hMetz : ∀ i j, i ≠ j → 0 ≤ W i j := fun i j _ => (hWpos i j).le
  have hM1 := sum_mutationMatrix κ ℓ q
  have hsu : 0 < ∑ i, u i := Finset.sum_pos (fun i _ => hu i) Finset.univ_nonempty
  set xs : Fin (ℓ + 1) → ℝ := (∑ i, u i)⁻¹ • u with hxs_def
  have hxs_pos : ∀ i, 0 < xs i := fun i => mul_pos (inv_pos.2 hsu) (hu i)
  have hxs1 : ∑ i, xs i = 1 := by
    simp [hxs_def, ← Finset.mul_sum, inv_mul_cancel₀ hsu.ne']
  have hxsW : xs ᵥ* W = r • xs := by
    rw [hxs_def, Matrix.smul_vecMul, huW, smul_comm]
  have hsumW : ∑ k, (xs ᵥ* W) k = r := by
    rw [hxsW]
    simp [← Finset.mul_sum, hxs1]
  have hphi : ∑ i, xs i * f i = r := by
    rw [← sum_vecMul_diagonal_mul hM1, ← hW_def, hsumW]
  have hstat : replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) xs = 0 := by
    rw [replicatorMutatorField_eq_vecMul_sub hM1, ← hW_def, hsumW, hxsW, sub_self]
  have hA : W.IsIrreducible := by
    rw [Matrix.isIrreducible_iff_exists_pow_pos fun i j => (hWpos i j).le]
    exact fun i j => ⟨1, one_pos, by simpa using hWpos i j⟩
  have hspec := MetaMathlibExt.Matrix.norm_le_of_mem_spectrum_of_vecMul_eq_smul hA hu huW
  refine ⟨hWpos, xs, ⟨fun i => (hxs_pos i).le, hxs1, hstat⟩, ?_, hxs_pos, ?_, ?_, ?_, ?_⟩
  · intro y hy0 hy1 hy
    rw [replicatorMutatorField_eq_vecMul_sub hM1, sub_eq_zero] at hy
    rw [(hirr.eq_of_vecMul_eq_smul hMetz hu huW hy0 hy1 hy).2]
  · rw [hphi]
    exact hxsW
  · rw [hphi]
    exact hspec.1
  · rw [hphi]
    exact hspec.2
  · intro x hx hx0 hx1
    refine hirr.tendsto_of_hasDerivAt_vecMul_sub hMetz hu huW (fun t ht => ?_) hx0 hx1
    rw [← replicatorMutatorField_eq_vecMul_sub hM1]
    exact hx t ht

/-- **Eigen's quasispecies model without mutation.** For `q = 0`, every alphabet size `κ`, every
genome length `ℓ` and all fitnesses `f` on `{0, …, ℓ}`, the class mutation matrix is the identity
and every vertex `eⱼ` of the simplex is a zero of Eigen's vector field. So for `ℓ ≥ 1` the zero in
the simplex is not unique, and no point attracts every solution started in the simplex.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the model with mutation probability `q`); derived here for
`q = 0`. -/
theorem eigen_q_zero (κ ℓ : ℕ) (f : Fin (ℓ + 1) → ℝ) :
    mutationMatrix κ ℓ 0 = 1 ∧
    (∀ j, replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ 0) (Pi.single j 1) = 0) ∧
    (1 ≤ ℓ → ¬ ∃! x : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧
      replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ 0) x = 0) ∧
    (1 ≤ ℓ → ¬ ∃ xs : Fin (ℓ + 1) → ℝ, ∀ x : ℝ → Fin (ℓ + 1) → ℝ,
      (∀ t, 0 ≤ t →
        HasDerivAt x (replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ 0) (x t)) t) →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs)) := by
  classical
  have hM := mutationMatrix_zero κ ℓ
  have hvert : ∀ j,
      replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ 0) (Pi.single j 1) = 0 := by
    intro j
    funext k
    rw [hM]
    by_cases h : k = j
    · subst h
      simp [replicatorMutatorField, meanFitness, Matrix.one_apply, Pi.single_apply]
    · simp [replicatorMutatorField, meanFitness, Matrix.one_apply, Pi.single_apply, h]
  have hsimp : ∀ j : Fin (ℓ + 1), (∀ i, 0 ≤ (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) i) ∧
      ∑ i, (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) i = 1 := fun j =>
    ⟨fun i => by by_cases h : i = j <;> simp [h], by simp⟩
  have hne : ∀ hℓ : 1 ≤ ℓ, (Pi.single (0 : Fin (ℓ + 1)) (1 : ℝ) : Fin (ℓ + 1) → ℝ) ≠
      Pi.single ⟨1, by omega⟩ 1 := by
    intro hℓ h
    have := congrFun h 0
    simp [Fin.ext_iff] at this
  refine ⟨hM, hvert, fun hℓ ⟨x, _, hx⟩ => hne hℓ ?_, fun hℓ ⟨xs, hxs⟩ => hne hℓ ?_⟩
  · exact (hx _ ⟨(hsimp 0).1, (hsimp 0).2, hvert 0⟩).trans
      (hx _ ⟨(hsimp _).1, (hsimp _).2, hvert _⟩).symm
  · have hconst : ∀ j, (Pi.single j (1 : ℝ) : Fin (ℓ + 1) → ℝ) = xs := fun j =>
      tendsto_nhds_unique tendsto_const_nhds (hxs (fun _ => Pi.single j 1)
        (fun t _ => by rw [hvert j]; exact hasDerivAt_const t _) (hsimp j).1 (hsimp j).2)
    exact (hconst 0).trans (hconst _).symm

/-- **Deterministic Moran version of Eigen's finite quasispecies model.** Let `κ ≥ 2`,
`0 < q < 1`, let `f` be positive fitnesses on the classes `{0, …, ℓ}` with class mutation matrix
`M`, and let `x*` have nonnegative entries summing to one with Eigen's vector field zero at `x*`.
Then a vector `y` with nonnegative entries summing to one is a fixed point of the map
`y ↦ (∑ᵢ yᵢ f(i) M(i, k) / ∑ᵢ yᵢ f(i))ₖ` iff Eigen's vector field is zero at `y`; and every
sequence with `xₖ(n + 1) = ∑ᵢ xᵢ(n) f(i) M(i, k) / ∑ᵢ xᵢ(n) f(i)` for all `n` and `k`, whose
initial value has nonnegative entries summing to one, converges to `x*`.

Dalmau (2017), Section 2, states this under Assumption (A1), `f(0) > f(k)` for `k ≥ 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2: the model (DM) and the remark after Proposition 2.1 that its fixed
point is the same `x*` and attracts its orbits. -/
theorem moran_finite_model (hκ : 2 ≤ κ) (hq0 : 0 < q) (hq1 : q < 1) {f : Fin (ℓ + 1) → ℝ}
    (hf : ∀ i, 0 < f i) {xs : Fin (ℓ + 1) → ℝ} (hxs0 : ∀ i, 0 ≤ xs i) (hxs1 : ∑ i, xs i = 1)
    (hxs : replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) xs = 0) :
    (∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      ((fun k => (∑ i, y i * f i * mutationMatrix κ ℓ q i k) / ∑ i, y i * f i) = y ↔
        replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) y = 0)) ∧
    ∀ x : ℕ → Fin (ℓ + 1) → ℝ,
      (∀ n k, x (n + 1) k =
        (∑ i, x n i * f i * mutationMatrix κ ℓ q i k) / ∑ i, x n i * f i) →
      (∀ i, 0 ≤ x 0 i) → ∑ i, x 0 i = 1 → Tendsto x atTop (𝓝 xs) := by
  classical
  set W := Matrix.diagonal f * mutationMatrix κ ℓ q with hW_def
  obtain ⟨hWpos, r, u, hu, huW⟩ := exists_perron_fitnessMatrix hκ hq0 hq1 hf
  have hirr := MetaMathlibExt.Matrix.IsSupportIrreducible.of_forall_ne_zero
    fun i j _ => (hWpos i j).ne'
  have hMetz : ∀ i j, i ≠ j → 0 ≤ W i j := fun i j _ => (hWpos i j).le
  have hM1 := sum_mutationMatrix κ ℓ q
  have hrow : ∀ (y : Fin (ℓ + 1) → ℝ) k, (y ᵥ* W) k = ∑ i, y i * f i * mutationMatrix κ ℓ q i k :=
    fun y k => by simp [hW_def, Matrix.vecMul, dotProduct, Matrix.diagonal_mul, mul_assoc]
  have hphi_pos : ∀ y : Fin (ℓ + 1) → ℝ, (∀ i, 0 ≤ y i) → ∑ i, y i = 1 →
      0 < ∑ i, y i * f i := by
    intro y hy0 hy1
    obtain ⟨i, hi⟩ : ∃ i, y i ≠ 0 := by
      by_contra h
      push Not at h
      simp [h] at hy1
    exact Finset.sum_pos' (fun j _ => mul_nonneg (hy0 j) (hf j).le)
      ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (hy0 i) (Ne.symm hi)) (hf i)⟩
  refine ⟨fun y hy0 hy1 => ?_, fun x hx hx0 hx1 => ?_⟩
  · have hp := (hphi_pos y hy0 hy1).ne'
    constructor
    · intro h
      funext k
      have hk := congrFun h k
      rw [div_eq_iff hp] at hk
      simp only [replicatorMutatorField, meanFitness, Pi.zero_apply]
      linarith
    · intro h
      funext k
      have hk := congrFun h k
      simp only [replicatorMutatorField, meanFitness, Pi.zero_apply] at hk
      rw [div_eq_iff hp]
      linarith
  · have hxW : ∀ n, x (n + 1) = (∑ k, (x n ᵥ* W) k)⁻¹ • (x n ᵥ* W) := by
      intro n
      funext k
      rw [hx n k, hW_def, sum_vecMul_diagonal_mul hM1, ← hW_def, Pi.smul_apply, smul_eq_mul,
        hrow, div_eq_inv_mul]
    have hlim := MetaMathlibExt.Matrix.tendsto_of_eq_inv_sum_smul_vecMul hWpos hu huW hxW hx0 hx1
    have hxsW : xs ᵥ* W = (∑ i, xs i * f i) • xs := by
      rw [replicatorMutatorField_eq_vecMul_sub hM1, sub_eq_zero, sum_vecMul_diagonal_mul hM1] at hxs
      rw [hW_def]
      exact hxs
    rwa [← (hirr.eq_of_vecMul_eq_smul hMetz hu huW hxs0 hxs1 hxsW).2] at hlim

/-! ### The infinite class system -/

/-- **Vector field of the infinite class system of the quasispecies model.** For fitnesses
`f : ℕ → ℝ`, a real `a` and a sequence `y : ℕ → ℝ`, the `k`-th entry is
`∑_{i=0}^{k} yᵢ f(i) e^{-a} a^{k-i} / (k-i)! - yₖ ∑_{i ≥ 0} yᵢ f(i)`, with the series
`∑_{i ≥ 0} yᵢ f(i)` read as `0` when it does not converge absolutely.

Dalmau (2017), Section 2, defines this system (Eig∞) for `a > 0` and fitnesses satisfying
Assumption (B): `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the system (Eig∞). -/
noncomputable def infiniteField (f : ℕ → ℝ) (a : ℝ) (y : ℕ → ℝ) (k : ℕ) : ℝ :=
  ∑ i ∈ Finset.range (k + 1), y i * f i * (Real.exp (-a) * a ^ (k - i) / (k - i).factorial) -
    y k * ∑' i, y i * f i

/-- **Stationary probability vectors of the infinite quasispecies system.** For fitnesses
`f : ℕ → ℝ` and a real `a`, the sequences `ρ : ℕ → ℝ` with `ρₖ ≥ 0` for every `k`, with
`∑ₖ ρₖ = 1` (a convergent series), and with
`∑_{i=0}^{k} ρᵢ f(i) e^{-a} a^{k-i} / (k-i)! = ρₖ ∑_{i ≥ 0} ρᵢ f(i)` for every `k`, the series
`∑_{i ≥ 0} ρᵢ f(i)` read as `0` when it does not converge absolutely.

Dalmau (2017), Section 2, considers the stationary solutions of (Eig∞) with `∑ₖ yₖ = 1`, for
`a > 0` and fitnesses satisfying Assumption (B).

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the paragraph before Proposition 2.2. -/
def IsStationaryProb (f : ℕ → ℝ) (a : ℝ) (ρ : ℕ → ℝ) : Prop :=
  (∀ k, 0 ≤ ρ k) ∧ HasSum ρ 1 ∧ ∀ k, infiniteField f a ρ k = 0

/-- **Index set `I(f)` of the infinite quasispecies system.** For fitnesses `f : ℕ → ℝ` and a
real `a`, the set
`I(f) = {i ∈ ℕ | f(i) e^{-a} > 1 and f(j) < f(i) for every j > i}`.

Dalmau (2017), Section 2, defines `I(f∞)` this way for `a > 0` and fitnesses satisfying
Assumption (B).

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the paragraph before Proposition 2.2. -/
def recordSet (f : ℕ → ℝ) (a : ℝ) : Set ℕ :=
  {i | 1 < f i * Real.exp (-a) ∧ ∀ j, i < j → f j < f i}

variable {f : ℕ → ℝ} {a : ℝ}

-- The unnormalized stationary weights with leading index `i`: `w i = 1`, `w k = 0` for
-- `k < i`, and `w k = (∑_{j<k} w j f(j) a^{k-j}/(k-j)!) / (f i - f k)` for `k > i`.
private noncomputable def weight (f : ℕ → ℝ) (a : ℝ) (i k : ℕ) : ℝ :=
  if k < i then 0 else if k = i then 1 else
    (∑ j : Fin k, weight f a i j * f j * (a ^ (k - j) / (k - j).factorial)) / (f i - f k)
termination_by k
decreasing_by exact j.isLt

private theorem weight_of_lt {i k : ℕ} (hk : k < i) : weight f a i k = 0 := by
  rw [weight, ite_eq_left hk]

private theorem weight_self (i : ℕ) : weight f a i i = 1 := by
  rw [weight]
  simp

private theorem weight_rec {i k : ℕ} (hik : i < k) (hf : f k < f i) :
    weight f a i k * (f i - f k) =
      ∑ j ∈ Finset.range k, weight f a i j * f j * (a ^ (k - j) / (k - j).factorial) := by
  rw [weight, ite_eq_right (by omega), ite_eq_right (by omega),
    div_mul_cancel₀ _ (sub_ne_zero.2 hf.ne'),
    Fin.sum_univ_eq_sum_range (fun j => weight f a i j * f j * (a ^ (k - j) / (k - j).factorial))]

-- If `f(j) < f(i)` for every `j > i`, the weights solve
-- `∑_{j ≤ k} w j f(j) a^{k-j}/(k-j)! = f(i) w k` for every `k`.
private theorem weight_conv {i : ℕ} (hrec : ∀ j, i < j → f j < f i) (k : ℕ) :
    ∑ j ∈ Finset.range (k + 1), weight f a i j * f j * (a ^ (k - j) / (k - j).factorial) =
      f i * weight f a i k := by
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
    mul_one]
  rcases lt_trichotomy k i with hk | hk | hk
  · rw [weight_of_lt hk, Finset.sum_eq_zero fun j hj => by
      rw [weight_of_lt (lt_trans (Finset.mem_range.1 hj) hk)]; ring]
    ring
  · subst hk
    rw [Finset.sum_eq_zero fun j hj => by rw [weight_of_lt (Finset.mem_range.1 hj)]; ring]
    ring
  · rw [← weight_rec hk (hrec k hk)]
    ring

-- The weights are nonnegative when `a ≥ 0`, `f ≥ 0` and `i` is a strict record from the right.
private theorem weight_nonneg (ha : 0 ≤ a) (hf0 : ∀ k, 0 ≤ f k) {i : ℕ}
    (hrec : ∀ j, i < j → f j < f i) (k : ℕ) : 0 ≤ weight f a i k := by
  induction k using Nat.strong_induction_on with
  | _ k ih =>
    rcases lt_trichotomy k i with hk | hk | hk
    · rw [weight_of_lt hk]
    · subst hk
      rw [weight_self]
      exact zero_le_one
    · have h := weight_rec (f := f) (a := a) hk (hrec k hk)
      have hsum : 0 ≤ ∑ j ∈ Finset.range k, weight f a i j * f j * (a ^ (k - j) /
          (k - j).factorial) := Finset.sum_nonneg fun j hj =>
        mul_nonneg (mul_nonneg (ih j (Finset.mem_range.1 hj)) (hf0 j)) (by positivity)
      have hpos : 0 < f i - f k := sub_pos.2 (hrec k hk)
      rw [← h] at hsum
      exact nonneg_of_mul_nonneg_left hsum hpos

-- For `a ≥ 0` and `g ≥ 0`: `∑_{k < n} ∑_{j ≤ k} gⱼ a^{k-j}/(k-j)! ≤ eᵃ ∑_{j < n} gⱼ`.
private theorem sum_conv_le (ha : 0 ≤ a) {g : ℕ → ℝ} (hg : ∀ j, 0 ≤ g j) (n : ℕ) :
    ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1), g j * (a ^ (k - j) / (k - j).factorial) ≤
      Real.exp a * ∑ j ∈ Finset.range n, g j := by
  rw [Finset.sum_range_diag_flip n (fun j m => g j * (a ^ m / m.factorial)), Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [← Finset.mul_sum, mul_comm]
  exact mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg ha _) (hg j)

-- The weights are summable when `i ∈ I(f)`, `a ≥ 0`, `f > 0` and `f → 1`.
private theorem summable_weight (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {i : ℕ} (hi : i ∈ recordSet f a) :
    Summable (weight f a i) := by
  obtain ⟨hi1, hrec⟩ := hi
  have hw0 := weight_nonneg ha (fun k => (hf0 k).le) hrec
  -- `f i > e^a`
  have hfi : Real.exp a < f i := by
    have h := mul_lt_mul_of_pos_right hi1 (Real.exp_pos a)
    rwa [one_mul, mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h
  set δ : ℝ := (f i - Real.exp a) / 2 with hδ
  have hδ0 : 0 < δ := by rw [hδ]; linarith
  -- eventually `f i - e^a f k ≥ δ`
  have hev : ∀ᶠ k in atTop, δ ≤ f i - Real.exp a * f k := by
    have h1 : Tendsto (fun k => f i - Real.exp a * f k) atTop (𝓝 (f i - Real.exp a * 1)) :=
      (hlim.const_mul _).const_sub _
    rw [mul_one] at h1
    exact h1.eventually (le_mem_nhds (by rw [hδ]; linarith))
  obtain ⟨K, hK⟩ := eventually_atTop.1 hev
  -- the key inequality `∑_{k < n} w k (f i - e^a f k) ≤ 0`
  have hkey : ∀ n, ∑ k ∈ Finset.range n, weight f a i k * (f i - Real.exp a * f k) ≤ 0 := by
    intro n
    have h1 : ∑ k ∈ Finset.range n, f i * weight f a i k ≤
        Real.exp a * ∑ k ∈ Finset.range n, weight f a i k * f k := by
      have := sum_conv_le ha (g := fun j => weight f a i j * f j)
        (fun j => mul_nonneg (hw0 j) (hf0 j).le) n
      simp only [mul_assoc] at this
      calc ∑ k ∈ Finset.range n, f i * weight f a i k
          = ∑ k ∈ Finset.range n, ∑ j ∈ Finset.range (k + 1),
              weight f a i j * (f j * (a ^ (k - j) / (k - j).factorial)) :=
            Finset.sum_congr rfl fun k _ => by
              rw [← weight_conv hrec k]
              exact Finset.sum_congr rfl fun j _ => by ring
        _ ≤ _ := this
    have h2 : ∑ k ∈ Finset.range n, weight f a i k * (f i - Real.exp a * f k) =
        ∑ k ∈ Finset.range n, f i * weight f a i k -
          Real.exp a * ∑ k ∈ Finset.range n, weight f a i k * f k := by
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun k _ => by ring
    linarith
  -- bounded partial sums
  set C : ℝ := ∑ k ∈ Finset.range K, weight f a i k * (Real.exp a * f k - f i) with hC
  refine summable_of_sum_range_le hw0 (c := ∑ k ∈ Finset.range K, weight f a i k + C / δ)
    fun n => ?_
  rcases le_total n K with hnK | hKn
  · have hC0 : 0 ≤ C / δ := by
      refine div_nonneg ?_ hδ0.le
      have := hkey K
      rw [hC]
      have h3 : ∑ k ∈ Finset.range K, weight f a i k * (Real.exp a * f k - f i) =
          -∑ k ∈ Finset.range K, weight f a i k * (f i - Real.exp a * f k) := by
        rw [← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have := Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hnK)
      (fun k _ _ => hw0 k) (f := weight f a i)
    linarith
  · have hsplit := Finset.sum_range_add_sum_Ico (weight f a i) hKn
    have htail : δ * ∑ k ∈ Finset.Ico K n, weight f a i k ≤ C := by
      have h4 := hkey n
      rw [← Finset.sum_range_add_sum_Ico _ hKn] at h4
      have h5 : δ * ∑ k ∈ Finset.Ico K n, weight f a i k ≤
          ∑ k ∈ Finset.Ico K n, weight f a i k * (f i - Real.exp a * f k) := by
        rw [Finset.mul_sum]
        exact Finset.sum_le_sum fun k hk => by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left (hK k (Finset.mem_Ico.1 hk).1) (hw0 k)
      have h6 : ∑ k ∈ Finset.range K, weight f a i k * (f i - Real.exp a * f k) = -C := by
        rw [hC, ← Finset.sum_neg_distrib]
        exact Finset.sum_congr rfl fun k _ => by ring
      linarith
    have : ∑ k ∈ Finset.Ico K n, weight f a i k ≤ C / δ := by
      rw [le_div_iff₀ hδ0, mul_comm]
      exact htail
    linarith

-- For `a ≥ 0`, the Poisson weights `e^{-a} aᵐ / m!` sum to one (Mathlib's
-- `ProbabilityTheory.hasSum_one_poissonMeasure`).
private theorem hasSum_poisson (ha : 0 ≤ a) :
    HasSum (fun m : ℕ => Real.exp (-a) * a ^ m / m.factorial) 1 := by
  have h := ProbabilityTheory.hasSum_one_poissonMeasure (Real.toNNReal a)
  simpa [Real.coe_toNNReal a ha] using h

-- For `a ≥ 0` and `∑ⱼ ‖gⱼ‖ < ∞`, the Cauchy product with the Poisson weights:
-- `∑ₖ ∑_{j ≤ k} gⱼ e^{-a} a^{k-j}/(k-j)! = ∑ⱼ gⱼ`.
private theorem hasSum_conv_poisson (ha : 0 ≤ a) {g : ℕ → ℝ} (hg : Summable fun j => ‖g j‖) :
    HasSum (fun k => ∑ j ∈ Finset.range (k + 1),
      g j * (Real.exp (-a) * a ^ (k - j) / (k - j).factorial)) (∑' j, g j) := by
  have hp := hasSum_poisson ha
  have hpn : Summable fun m : ℕ => ‖Real.exp (-a) * a ^ m / m.factorial‖ :=
    hp.summable.congr fun m => (Real.norm_of_nonneg (by positivity)).symm
  have h := hasSum_sum_range_mul_of_summable_norm hg hpn
  rwa [hp.tsum_eq, mul_one] at h

-- A real sequence converging to `1` is bounded.
private theorem exists_abs_le_of_tendsto (hlim : Tendsto f atTop (𝓝 1)) :
    ∃ B, ∀ k, |f k| ≤ B := by
  obtain ⟨B, hB⟩ := (Metric.isBounded_range_of_tendsto f hlim).exists_norm_le
  exact ⟨B, fun k => hB _ ⟨k, rfl⟩⟩

private theorem summable_norm_mul_of_abs_le {y : ℕ → ℝ} (hy : Summable y) (hy0 : ∀ k, 0 ≤ y k)
    {B : ℝ} (hB : ∀ k, |f k| ≤ B) : Summable fun j => ‖y j * f j‖ :=
  (hy.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun j => by
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (hy0 j)]
    exact mul_le_mul_of_nonneg_left (hB j) (hy0 j)

-- If `yₖ = 0` for `k < i`, `yᵢ > 0` and the `i`-th coordinate of the infinite field vanishes at
-- `y`, then `∑ⱼ yⱼ f(j) = f(i) e^{-a}`.
private theorem mean_eq_of_field {y : ℕ → ℝ} {i : ℕ} (hzero : ∀ k < i, y k = 0) (hi : 0 < y i)
    (hfield : infiniteField f a y i = 0) : ∑' j, y j * f j = f i * Real.exp (-a) := by
  have h : ∑ j ∈ Finset.range (i + 1), y j * f j *
      (Real.exp (-a) * a ^ (i - j) / (i - j).factorial) = y i * (f i * Real.exp (-a)) := by
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hzero j (Finset.mem_range.1 hj)]; ring]
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
    ring
  have h2 := sub_eq_zero.1 hfield
  rw [h] at h2
  exact (mul_left_cancel₀ hi.ne' h2).symm

/-- **Stationary states of the infinite quasispecies system.** Let `a ≥ 0` and let `f : ℕ → ℝ`
be positive fitnesses with `f(k) → 1`. For every `i ∈ I(f)`, that is every `i` with
`f(i) e^{-a} > 1` and `f(j) < f(i)` for all `j > i`, there is exactly one stationary probability
vector `ρ` of the infinite class system with `ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ`.

Dalmau (2017), Proposition 2.2, states, for `a > 0` and fitnesses satisfying Assumption (B)
(`f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`), that the system has as many stationary solutions
as `I(f)` has elements, and that the solution associated with `i ∈ I(f)` has
`ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ`. The count is false without the condition that `f(i) e^{-a} ≠ 1` for
every `i` with `f(j) < f(i)` for all `j > i`; with that condition, which corrects it, the count is
`exists_recordSet_equiv_isStationaryProb`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, Proposition 2.2. -/
theorem existsUnique_isStationaryProb (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {i : ℕ} (hi : i ∈ recordSet f a) :
    ∃! ρ : ℕ → ℝ, IsStationaryProb f a ρ ∧ (∀ k < i, ρ k = 0) ∧ 0 < ρ i := by
  obtain ⟨hi1, hrec⟩ := hi
  have hw0 := weight_nonneg ha (fun k => (hf0 k).le) hrec
  have hws := summable_weight ha hf0 hlim ⟨hi1, hrec⟩
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  set S := ∑' k, weight f a i k with hS_def
  have hS : 0 < S := by
    have h := hws.sum_le_tsum {i} fun k _ => hw0 k
    rw [Finset.sum_singleton, weight_self] at h
    linarith
  -- the convolution identity in Poisson form
  have hterm : ∀ k, ∑ j ∈ Finset.range (k + 1), weight f a i j * f j *
      (Real.exp (-a) * a ^ (k - j) / (k - j).factorial) =
        Real.exp (-a) * (f i * weight f a i k) := by
    intro k
    rw [← weight_conv hrec k, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hmean : ∑' j, weight f a i j * f j = Real.exp (-a) * (f i * S) := by
    have h1 := hasSum_conv_poisson ha (summable_norm_mul_of_abs_le hws hw0 hB)
    simp only [hterm] at h1
    exact h1.unique ((hws.hasSum.mul_left (f i)).mul_left _)
  refine ⟨fun k => weight f a i k / S, ⟨⟨fun k => div_nonneg (hw0 k) hS.le, ?_, fun k => ?_⟩,
    fun k hk => by simp [weight_of_lt hk], by simpa [weight_self] using hS⟩, ?_⟩
  · convert hws.hasSum.div_const S using 1
    exact (div_self hS.ne').symm
  · have hmean' : ∑' j, weight f a i j / S * f j = Real.exp (-a) * f i := by
      simp only [div_mul_eq_mul_div, tsum_div_const, hmean]
      field_simp
    rw [infiniteField, hmean', sub_eq_zero]
    calc ∑ j ∈ Finset.range (k + 1), weight f a i j / S * f j *
          (Real.exp (-a) * a ^ (k - j) / (k - j).factorial)
        = (∑ j ∈ Finset.range (k + 1), weight f a i j * f j *
            (Real.exp (-a) * a ^ (k - j) / (k - j).factorial)) / S := by
          rw [Finset.sum_div]
          exact Finset.sum_congr rfl fun j _ => by ring
      _ = Real.exp (-a) * (f i * weight f a i k) / S := by rw [hterm k]
      _ = weight f a i k / S * (Real.exp (-a) * f i) := by ring
  · rintro σ ⟨⟨hσ0, hσ1, hσf⟩, hσz, hσi⟩
    have hlam := mean_eq_of_field hσz hσi (hσf i)
    have hprop : ∀ k, σ k = σ i * weight f a i k := by
      intro k
      induction k using Nat.strong_induction_on with
      | _ k ih =>
        rcases lt_trichotomy k i with hk | hk | hk
        · rw [hσz k hk, weight_of_lt hk, mul_zero]
        · subst hk
          rw [weight_self, mul_one]
        · have hfk := hrec k hk
          have h := sub_eq_zero.1 (hσf k)
          rw [hlam, Finset.sum_range_succ] at h
          have hsum : ∑ j ∈ Finset.range k, σ j * f j *
              (Real.exp (-a) * a ^ (k - j) / (k - j).factorial) =
                Real.exp (-a) * (σ i * (weight f a i k * (f i - f k))) := by
            rw [weight_rec hk hfk, Finset.mul_sum, Finset.mul_sum]
            exact Finset.sum_congr rfl fun j hj => by
              rw [ih j (Finset.mem_range.1 hj)]; ring
          rw [hsum] at h
          simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one] at h
          have hne : Real.exp (-a) * (f i - f k) ≠ 0 :=
            mul_ne_zero (Real.exp_pos _).ne' (sub_ne_zero.2 hfk.ne')
          have h3 : σ k * (Real.exp (-a) * (f i - f k)) =
              σ i * weight f a i k * (Real.exp (-a) * (f i - f k)) := by linarith
          exact mul_right_cancel₀ hne h3
    have hσfun : σ = fun k => σ i * weight f a i k := funext hprop
    have h1 : σ i * S = 1 := by
      have := hws.hasSum.mul_left (σ i)
      rw [← hσfun] at this
      exact this.unique hσ1
    funext k
    rw [hprop k, eq_div_iff hS.ne', mul_comm, ← mul_assoc, mul_comm S, h1, one_mul]

-- Tail inequality: let `a ≥ 0`, `f ≥ 0` and `|f| ≤ B`. If `y ≥ 0` is summable, solves
-- `∑_{j ≤ k} yⱼ f(j) e^{-a} a^{k-j}/(k-j)! = lam yₖ` for every `k`, has `y K > 0`, and `f ≥ c`
-- from `K` on, then `c ≤ lam`.
private theorem le_of_tail (ha : 0 ≤ a) (hf0 : ∀ k, 0 ≤ f k) {B : ℝ} (hB : ∀ k, |f k| ≤ B)
    {y : ℕ → ℝ} (hy0 : ∀ k, 0 ≤ y k) (hys : Summable y) {lam : ℝ}
    (hy : ∀ k, ∑ j ∈ Finset.range (k + 1), y j * f j *
      (Real.exp (-a) * a ^ (k - j) / (k - j).factorial) = lam * y k)
    {K : ℕ} (hK : 0 < y K) {c : ℝ} (hc : ∀ j, K ≤ j → c ≤ f j) : c ≤ lam := by
  classical
  set g : ℕ → ℝ := fun j => if K ≤ j then y j * f j else 0 with hg
  set yK : ℕ → ℝ := fun j => if K ≤ j then y j else 0 with hyK
  have hpw : ∀ m : ℕ, 0 ≤ Real.exp (-a) * a ^ m / m.factorial := fun m => by positivity
  have hyKs : Summable yK := hys.of_nonneg_of_le (fun j => by
    simp only [hyK]; split_ifs <;> simp [hy0 j]) fun j => by
      simp only [hyK]; split_ifs <;> simp [hy0 j]
  have hgs : Summable fun j => ‖g j‖ :=
    (summable_norm_mul_of_abs_le hys hy0 hB).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun j => by
        simp only [hg]
        split_ifs
        · simp
        · simp only [norm_zero]
          positivity
  have h1 := hasSum_conv_poisson ha hgs
  have h2 : HasSum (fun k => lam * yK k) (lam * ∑' j, yK j) := hyKs.hasSum.mul_left lam
  have hle : ∑' j, g j ≤ lam * ∑' j, yK j := by
    refine hasSum_le (fun k => ?_) h1 h2
    by_cases hk : K ≤ k
    · simp only [hyK, hk, ↓reduceIte, ← hy k]
      refine Finset.sum_le_sum fun j _ => ?_
      refine mul_le_mul_of_nonneg_right ?_ (hpw _)
      simp only [hg]
      split_ifs
      · exact le_rfl
      · exact mul_nonneg (hy0 j) (hf0 j)
    · simp only [hyK, hk, ↓reduceIte, mul_zero]
      refine le_of_eq (Finset.sum_eq_zero fun j hj => ?_)
      have : ¬ K ≤ j := by
        have := Finset.mem_range.1 hj
        omega
      simp [hg, this]
  have hge : c * ∑' j, yK j ≤ ∑' j, g j := by
    refine hasSum_le (fun j => ?_) (hyKs.hasSum.mul_left c) (hgs.of_norm.hasSum)
    simp only [hyK, hg]
    split_ifs with hj
    · rw [mul_comm]
      exact mul_le_mul_of_nonneg_left (hc j hj) (hy0 j)
    · simp
  have hT : 0 < ∑' j, yK j := by
    have h := hyKs.sum_le_tsum {K} fun j _ => by
      simp only [hyK]; split_ifs <;> simp [hy0 j]
    simp only [Finset.sum_singleton, hyK, le_rfl, ↓reduceIte] at h
    linarith
  exact le_of_mul_le_mul_right (hge.trans hle) hT

/-- **Leading index of a stationary state of the infinite quasispecies system.** Let `a > 0` and
let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Every stationary probability vector `ρ` of
the infinite class system has an index `i` with `ρ₀ = ⋯ = ρ_{i-1} = 0 < ρᵢ` such that, for every
`j > i`, `f(j) < f(i)` and `ρⱼ > 0`; its mean fitness `∑ₖ ρₖ f(k)` is `f(i) e^{-a}`, and
`f(i) e^{-a} ≥ 1`. In particular `i ∈ I(f)` whenever `f(i) e^{-a} ≠ 1`.

Dalmau (2017) works with `a > 0` and fitnesses satisfying Assumption (B), which also asks
`f(0) > f(k)` for `k ≥ 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the stationary solutions of Proposition 2.2) and Section 6 (the
mean-fitness argument); derived here in this form. -/
theorem isStationaryProb_leading (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {ρ : ℕ → ℝ} (hρ : IsStationaryProb f a ρ) :
    ∃ i, (∀ k < i, ρ k = 0) ∧ 0 < ρ i ∧ (∀ j, i < j → f j < f i ∧ 0 < ρ j) ∧
      ∑' k, ρ k * f k = f i * Real.exp (-a) ∧ 1 ≤ f i * Real.exp (-a) ∧
      (f i * Real.exp (-a) ≠ 1 → i ∈ recordSet f a) := by
  classical
  obtain ⟨hρ0, hρ1, hρf⟩ := hρ
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hex : ∃ k, ρ k ≠ 0 := by
    by_contra h
    push Not at h
    have : HasSum ρ 0 := by
      rw [show ρ = 0 from funext h]
      exact hasSum_zero
    exact one_ne_zero (hρ1.unique this)
  set i := Nat.find hex with hi_def
  have hzero : ∀ k < i, ρ k = 0 := fun k hk => by
    by_contra h
    exact Nat.find_min hex hk h
  have hi : 0 < ρ i := lt_of_le_of_ne (hρ0 i) (Ne.symm (Nat.find_spec hex))
  have hlam := mean_eq_of_field hzero hi (hρf i)
  have hpw : ∀ m : ℕ, 0 ≤ Real.exp (-a) * a ^ m / m.factorial := fun m => by positivity
  have hpos : ∀ j, i < j → f j < f i ∧ 0 < ρ j := by
    intro j hj
    have h := sub_eq_zero.1 (hρf j)
    rw [hlam, Finset.sum_range_succ] at h
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at h
    have hsum : 0 < ∑ l ∈ Finset.range j, ρ l * f l *
        (Real.exp (-a) * a ^ (j - l) / (j - l).factorial) := by
      refine lt_of_lt_of_le ?_ (Finset.single_le_sum (fun l _ => mul_nonneg (mul_nonneg
        (hρ0 l) (hf0 l).le) (hpw _)) (Finset.mem_range.2 hj))
      exact mul_pos (mul_pos hi (hf0 i)) (by positivity)
    have hkey : 0 < ρ j * (f i - f j) * Real.exp (-a) := by nlinarith
    have hρj : 0 < ρ j := by
      rcases (hρ0 j).lt_or_eq with h' | h'
      · exact h'
      · rw [← h'] at hkey
        simp at hkey
    refine ⟨?_, hρj⟩
    have h4 := (mul_pos_iff_of_pos_left hρj).1 ((mul_pos_iff_of_pos_right (Real.exp_pos _)).1 hkey)
    linarith
  have hge : 1 ≤ f i * Real.exp (-a) := by
    refine le_of_forall_pos_lt_add fun ε hε => ?_
    obtain ⟨K0, hK0⟩ := eventually_atTop.1 (hlim.eventually (lt_mem_nhds (show 1 - ε / 2 < 1
      by linarith)))
    have hstat : ∀ k, ∑ j ∈ Finset.range (k + 1), ρ j * f j *
        (Real.exp (-a) * a ^ (k - j) / (k - j).factorial) = (f i * Real.exp (-a)) * ρ k := by
      intro k
      rw [← hlam, mul_comm]
      exact sub_eq_zero.1 (hρf k)
    have h := le_of_tail ha.le (fun k => (hf0 k).le) hB hρ0 hρ1.summable hstat
      (K := max K0 (i + 1)) (hpos _ (by omega)).2 (c := 1 - ε / 2)
      fun j hj => (hK0 j (le_of_max_le_left hj)).le
    linarith
  refine ⟨i, hzero, hi, hpos, hlam, hge, fun hne => ⟨lt_of_le_of_ne hge (Ne.symm hne),
    fun j hj => (hpos j hj).1⟩⟩

/-- **Number of stationary states of the infinite quasispecies system.** Let `a > 0` and let
`f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`, such that `f(i) e^{-a} ≠ 1` for every `i` with
`f(j) < f(i)` for all `j > i`. Then there is a bijection `i ↦ ρⁱ` from `I(f)` onto the set of
stationary probability vectors of the infinite class system, with `ρⁱ₀ = ⋯ = ρⁱ_{i-1} = 0 < ρⁱᵢ`
for every `i ∈ I(f)`.

Dalmau (2017), Proposition 2.2, states this for fitnesses satisfying Assumption (B), which also
asks `f(0) > f(k)` for `k ≥ 1`, without the condition on `f(i) e^{-a}`; the condition corrects
it.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, Proposition 2.2. -/
theorem exists_recordSet_equiv_isStationaryProb (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1))
    (hne : ∀ i, (∀ j, i < j → f j < f i) → f i * Real.exp (-a) ≠ 1) :
    ∃ e : recordSet f a ≃ {ρ : ℕ → ℝ // IsStationaryProb f a ρ},
      ∀ i : recordSet f a, (∀ k < (i : ℕ), (e i : ℕ → ℝ) k = 0) ∧ 0 < (e i : ℕ → ℝ) i := by
  classical
  have hex : ∀ i : recordSet f a,
      ∃! ρ : ℕ → ℝ, IsStationaryProb f a ρ ∧ (∀ k < (i : ℕ), ρ k = 0) ∧ 0 < ρ i :=
    fun i => existsUnique_isStationaryProb ha.le hf0 hlim i.2
  choose g hg using hex
  set F : recordSet f a → {ρ : ℕ → ℝ // IsStationaryProb f a ρ} :=
    fun i => ⟨g i, (hg i).1.1⟩ with hF
  have hinj : Function.Injective F := by
    intro i j hij
    have h1 : g i = g j := congrArg Subtype.val hij
    by_contra hne'
    have hne'' : (i : ℕ) ≠ j := fun h => hne' (Subtype.ext h)
    rcases lt_or_gt_of_ne hne'' with h | h
    · have := (hg j).1.2.1 i h
      rw [← h1] at this
      exact (hg i).1.2.2.ne' this
    · have := (hg i).1.2.1 j h
      rw [h1] at this
      exact (hg j).1.2.2.ne' this
  have hsurj : Function.Surjective F := by
    rintro ⟨ρ, hρ⟩
    obtain ⟨i, hz, hpos, hrec, -, -, hmem⟩ := isStationaryProb_leading ha hf0 hlim hρ
    have hi : i ∈ recordSet f a := hmem (hne i fun j hj => (hrec j hj).1)
    exact ⟨⟨i, hi⟩, Subtype.ext ((hg ⟨i, hi⟩).2 ρ ⟨hρ, hz, hpos⟩).symm⟩
  exact ⟨Equiv.ofBijective F ⟨hinj, hsurj⟩, fun i => ⟨(hg i).1.2.1, (hg i).1.2.2⟩⟩

/-- **Deterministic Moran version of the infinite quasispecies system: fixed points.** Let
`f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`, let `a` be real, and let `ρ : ℕ → ℝ` have
nonnegative entries with `∑ₖ ρₖ = 1`. Then
`ρₖ = ∑_{i=0}^{k} ρᵢ f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} ρᵢ f(i)` for every `k` iff `ρ` is a
stationary probability vector of the infinite class system.

Dalmau (2017), Section 2, notes this for `a > 0` and fitnesses satisfying Assumption (B),
`f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the stationary solutions of (Eig∞) coincide with the fixed points
of (DM∞)). -/
theorem moran_fixed_iff_isStationaryProb (hf0 : ∀ k, 0 < f k) (hlim : Tendsto f atTop (𝓝 1))
    {ρ : ℕ → ℝ} (hρ0 : ∀ k, 0 ≤ ρ k) (hρ1 : HasSum ρ 1) :
    (∀ k, ρ k = (∑ i ∈ Finset.range (k + 1), ρ i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, ρ i * f i) ↔
      IsStationaryProb f a ρ := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hs : Summable fun i => ρ i * f i :=
    (summable_norm_mul_of_abs_le hρ1.summable hρ0 hB).of_norm
  have hmean : 0 < ∑' i, ρ i * f i := by
    obtain ⟨k, hk⟩ : ∃ k, ρ k ≠ 0 := by
      by_contra h
      push Not at h
      have : HasSum ρ 0 := by
        rw [show ρ = 0 from funext h]
        exact hasSum_zero
      exact one_ne_zero (hρ1.unique this)
    exact hs.tsum_pos (fun i => mul_nonneg (hρ0 i) (hf0 i).le) k
      (mul_pos (lt_of_le_of_ne (hρ0 k) (Ne.symm hk)) (hf0 k))
  constructor
  · intro h
    refine ⟨hρ0, hρ1, fun k => ?_⟩
    have hk := h k
    rw [eq_div_iff hmean.ne'] at hk
    rw [infiniteField, ← hk, sub_self]
  · rintro ⟨-, -, hf⟩ k
    rw [eq_div_iff hmean.ne', ← sub_eq_zero.1 (hf k)]

/-- **Solutions of the infinite quasispecies system.** For fitnesses `f : ℕ → ℝ` and a real `a`,
a map `y` from `ℝ` to the space `ℓ¹` of absolutely summable real sequences solves the infinite
class system when, at every time `t ≥ 0`, it is differentiable in the `ℓ¹` norm with derivative
the sequence
`(∑_{i=0}^{k} yᵢ(t) f(i) e^{-a} a^{k-i} / (k-i)! - yₖ(t) ∑_{i ≥ 0} yᵢ(t) f(i))ₖ`, the series
`∑_{i ≥ 0} yᵢ(t) f(i)` read as `0` when it does not converge absolutely.

Dalmau (2017), Section 2, takes the maximal solution in `ℓ¹` of the Cauchy problem for (Eig∞),
on an open time interval containing `0`, for `a > 0` and fitnesses satisfying Assumption (B).

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the paragraph on solutions in `ℓ¹`. -/
def IsInfiniteSolution (f : ℕ → ℝ) (a : ℝ) (y : ℝ → ℓ¹(ℕ, ℝ)) : Prop :=
  ∀ t, 0 ≤ t → ∃ v : ℓ¹(ℕ, ℝ), HasDerivAt y v t ∧ ⇑v = infiniteField f a ⇑(y t)

-- Elements of `ℓ¹` are absolutely summable, with norm the sum of the absolute values, and their
-- products with a bounded `f` (`|f| ≤ B`) are absolutely summable.
private theorem summable_norm_lp (z : ℓ¹(ℕ, ℝ)) : Summable fun i => ‖z i‖ := by
  simpa using (lp.memℓp z).summable (by norm_num : 0 < (1 : ENNReal).toReal)

private theorem norm_lp_eq_tsum (z : ℓ¹(ℕ, ℝ)) : ‖z‖ = ∑' i, ‖z i‖ := by
  rw [lp.norm_eq_tsum_rpow (by norm_num : 0 < (1 : ENNReal).toReal)]
  simp

private theorem summable_norm_mul_lp {B : ℝ} (hB : ∀ k, |f k| ≤ B) (z : ℓ¹(ℕ, ℝ)) :
    Summable fun i => ‖z i * f i‖ :=
  ((summable_norm_lp z).mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _) fun i => by
    rw [norm_mul, Real.norm_eq_abs (f i)]
    exact mul_le_mul_of_nonneg_left (hB i) (norm_nonneg _)

private theorem summable_mul_lp {B : ℝ} (hB : ∀ k, |f k| ≤ B) (z : ℓ¹(ℕ, ℝ)) :
    Summable fun i => z i * f i :=
  (summable_norm_mul_lp hB z).of_norm

-- For `|f| ≤ B`, the pairing `z ↦ ∑ zᵢ f(i)` of `ℓ¹` with `f`, as a continuous linear functional.
private noncomputable def pairing (f : ℕ → ℝ) (B : ℝ) (hB : ∀ k, |f k| ≤ B) :
    ℓ¹(ℕ, ℝ) →L[ℝ] ℝ :=
  LinearMap.mkContinuous
    { toFun := fun z => ∑' i, z i * f i
      map_add' := fun z w => by
        simp only [lp.coeFn_add, Pi.add_apply, add_mul]
        exact (summable_mul_lp hB z).tsum_add (summable_mul_lp hB w)
      map_smul' := fun c z => by
        simp only [lp.coeFn_smul, Pi.smul_apply, smul_eq_mul, mul_assoc, RingHom.id_apply]
        exact tsum_mul_left }
    B fun z => by
      change ‖∑' i, z i * f i‖ ≤ B * ‖z‖
      rw [norm_lp_eq_tsum, ← tsum_mul_left]
      refine (norm_tsum_le_tsum_norm (summable_norm_mul_lp hB z)).trans ?_
      refine (summable_norm_mul_lp hB z).tsum_le_tsum (fun i => ?_)
        ((summable_norm_lp z).mul_left B)
      rw [norm_mul, Real.norm_eq_abs (f i), mul_comm]
      exact mul_le_mul_of_nonneg_right (hB i) (norm_nonneg _)

private theorem pairing_apply {B : ℝ} (hB : ∀ k, |f k| ≤ B) (z : ℓ¹(ℕ, ℝ)) :
    pairing f B hB z = ∑' i, z i * f i := rfl

/-- **The set `E` is positively invariant for the infinite quasispecies system.** Let `a ≥ 0`, let
`f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`, and let `y` solve the infinite class system.
If `y(0)` has nonnegative entries with `∑ₖ yₖ(0) = 1`, then for every `t ≥ 0` the entries of
`y(t)` are nonnegative and `∑ₖ yₖ(t) = 1`.

Dalmau (2017), Section 2, states this for `a > 0` and fitnesses satisfying Assumption (B),
`f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2, the paragraph on solutions in `ℓ¹`. -/
theorem isInfiniteSolution_mem_E (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y)
    (h0 : ∀ k, 0 ≤ y 0 k) (h1 : ∑' k, y 0 k = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ k, 0 ≤ y t k) ∧ ∑' k, y t k = 1 := by
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  set P := pairing f B hB with hP
  choose! v hv hvf using hy
  have hφc : ContinuousOn (fun s => P (y s)) (Set.Ici 0) := fun s hs =>
    (P.continuous.continuousAt.comp (hv s hs).continuousAt).continuousWithinAt
  have hcoord : ∀ k s, 0 ≤ s → HasDerivAt (fun s => y s k) (infiniteField f a (y s) k) s := by
    intro k s hs
    have h := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).hasFDerivAt.comp_hasDerivAt s (hv s hs)
    rw [← congrFun (hvf s hs) k]
    exact h
  have hpw : ∀ m : ℕ, 0 ≤ Real.exp (-a) * a ^ m / m.factorial := fun m => by positivity
  have hnonneg : ∀ k s, 0 ≤ s → 0 ≤ y s k := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro s hs
      set c : ℝ → ℝ := fun r => f k * Real.exp (-a) - P (y (max r 0)) with hc_def
      have hc : Continuous c := continuous_const.sub
        (hφc.comp_continuous (continuous_id.max continuous_const) fun r => le_max_right r 0)
      refine MathlibExt.Analysis.ODE.DiscreteDelay.nonneg_of_hasDerivWithinAt_eq_mul_add
        (u := fun r => y r k) (c := c) (A := fun r => ∑ i ∈ Finset.range k,
          y r i * f i * (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) (t₀ := 0) (t₁ := s)
        hc (fun r hr => (hcoord k r hr.1).continuousAt.continuousWithinAt) (fun r hr => ?_)
        (fun r hr => Finset.sum_nonneg fun i hi => mul_nonneg (mul_nonneg
          (ih i (Finset.mem_range.1 hi) r hr.1) (hf0 i).le) (hpw _)) (h0 k) s ⟨hs, le_rfl⟩
      have h := (hcoord k r hr.1).hasDerivWithinAt (s := Set.Ici r)
      convert h using 1
      simp only [hc_def, max_eq_left hr.1, infiniteField, Finset.sum_range_succ, Nat.sub_self,
        pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, mul_one, hP, pairing_apply]
      ring
  refine ⟨fun k => hnonneg k t ht, ?_⟩
  have hsum : ∀ s, 0 ≤ s → HasDerivAt (fun s => ∑' k, y s k)
      (P (y s) - P (y s) * ∑' k, y s k) s := by
    intro s hs
    have h := (lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)).hasFDerivAt.comp_hasDerivAt s (hv s hs)
    have hfun : (⇑(lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ)) ∘ y) = fun s => ∑' k, y s k := rfl
    have hval : lp.tsumCLM (α := ℕ) (𝕜 := ℝ) (E := ℝ) (v s) = ∑' k, v s k := rfl
    rw [hfun, hval, hvf s hs] at h
    convert h using 1
    have hconv := hasSum_conv_poisson ha (g := fun i => y s i * f i)
      (summable_norm_mul_lp hB (y s))
    have hys := (summable_norm_lp (y s)).of_norm
    have hfield : (fun k => infiniteField f a (y s) k) = fun k =>
        ∑ i ∈ Finset.range (k + 1), y s i * f i *
          (Real.exp (-a) * a ^ (k - i) / (k - i).factorial) - y s k * P (y s) := by
      funext k
      rw [infiniteField, hP, pairing_apply]
    rw [show (infiniteField f a ⇑(y s)) = fun k => infiniteField f a (y s) k from rfl, hfield,
      (hconv.summable).tsum_sub (hys.mul_right _), hconv.tsum_eq, tsum_mul_right,
      ← pairing_apply hB]
    ring
  -- `1 - ∑ₖ yₖ` solves `d' = -P(y) d` with a coefficient continuous on `[0, ∞)`
  have hd : ∀ s ∈ Set.Ici (0 : ℝ), HasDerivAt (fun s => 1 - ∑' k, y s k)
      (-P (y s) * (1 - ∑' k, y s k)) s := fun s hs => by
    convert (hsum s hs).const_sub 1 using 1
    ring
  have h0 := MetaMathlibExt.eq_zero_of_hasDerivAt_eq_mul isPreconnected_Ici hφc.neg hd
    (Set.mem_Ici.2 le_rfl) (by simp [h1]) t ht
  linarith

/-! ### Convergence of the finite stationary points -/

-- The class mutation weights with natural-number indices.
private noncomputable def mutationWeight (κ ℓ : ℕ) (q : ℝ) (i k : ℕ) : ℝ :=
  ∑ b ∈ Finset.range (i + 1), ∑ c ∈ Finset.range (ℓ - i + 1),
    if i - b + c = k then
      (i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c))
    else 0

private theorem mutationMatrix_eq_weight (κ ℓ : ℕ) (q : ℝ) (i k : Fin (ℓ + 1)) :
    mutationMatrix κ ℓ q i k = mutationWeight κ ℓ q i k := rfl

-- For `i ≤ k` and `k + i ≤ ℓ`, only `c = k - (i - b)` contributes.
private theorem mutationWeight_of_le {i k : ℕ} (hik : i ≤ k) (hℓ : k + i ≤ ℓ) :
    mutationWeight κ ℓ q i k = ∑ b ∈ Finset.range (i + 1),
      (i.choose b * (q / ((κ : ℝ) - 1)) ^ b * (1 - q / ((κ : ℝ) - 1)) ^ (i - b)) *
        ((ℓ - i).choose (k - (i - b)) * q ^ (k - (i - b)) *
          (1 - q) ^ (ℓ - i - (k - (i - b)))) := by
  unfold mutationWeight
  refine Finset.sum_congr rfl fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  rw [Finset.sum_eq_single (k - (i - b))]
  · rw [ite_eq_left (by omega)]
  · intro c _ hc
    rw [ite_eq_right (by omega)]
  · intro h
    exact absurd (Finset.mem_range.2 (by omega)) h

-- For `a ≥ 0`, `ℓₙ → ∞` and `qₙ ∈ [0, 1]` with `qₙ → 0` and `ℓₙ qₙ → a`:
-- `M(i, k) → e^{-a} a^{k-i} / (k-i)!` for `i ≤ k`.
private theorem tendsto_mutationWeight {a : ℝ} (ha : 0 ≤ a) {ℓ : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) {i k : ℕ} (hik : i ≤ k) :
    Tendsto (fun n => mutationWeight κ (ℓ n) (q n) i k) atTop
      (𝓝 (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) := by
  have hp0 : Tendsto (fun n => q n / ((κ : ℝ) - 1)) atTop (𝓝 0) := by
    simpa using hq0.div_const ((κ : ℝ) - 1)
  have hT1 : ∀ b, Tendsto (fun n => (i.choose b * (q n / ((κ : ℝ) - 1)) ^ b *
      (1 - q n / ((κ : ℝ) - 1)) ^ (i - b) : ℝ)) atTop (𝓝 (if b = 0 then 1 else 0)) := by
    intro b
    have h := ((tendsto_const_nhds (x := (i.choose b : ℝ))).mul (hp0.pow b)).mul
      ((tendsto_const_nhds (x := (1 : ℝ)).sub hp0).pow (i - b))
    convert h using 2
    by_cases hb : b = 0 <;> simp [hb]
  have hT2 : ∀ c, Tendsto (fun n => ((ℓ n - i).choose c * q n ^ c *
      (1 - q n) ^ (ℓ n - i - c) : ℝ)) atTop (𝓝 (Real.exp (-a) * a ^ c / c.factorial)) := by
    intro c
    have hNp : Tendsto (fun n => ((ℓ n - i : ℕ) : ℝ) * q n) atTop
        (𝓝 ((Real.toNNReal a : NNReal) : ℝ)) := by
      have h1 : Tendsto (fun n => (ℓ n : ℝ) * q n - i * q n) atTop (𝓝 (a - i * 0)) :=
        hℓq.sub (hq0.const_mul _)
      rw [mul_zero, sub_zero] at h1
      rw [Real.coe_toNNReal a ha]
      refine h1.congr' ?_
      filter_upwards [hℓ.eventually_ge_atTop i] with n hn
      rw [Nat.cast_sub hn]
      ring
    have h := ProbabilityTheory.tendsto_binomial_real_singleton_poisson
      (N := fun n => ℓ n - i) (p := fun n => ⟨q n, hq n⟩) (r := Real.toNNReal a)
      (by simpa using hq0) hNp c
    simp only [ProbabilityTheory.binomial_real_singleton,
      ProbabilityTheory.poissonMeasure_real_singleton, Real.coe_toNNReal a ha] at h
    simpa using h
  have hsum := tendsto_finsetSum (Finset.range (i + 1)) fun b _ =>
    (hT1 b).mul (hT2 (k - (i - b)))
  rw [Finset.sum_eq_single 0 (fun b _ hb => by simp [hb]) (fun h => absurd
    (Finset.mem_range.2 (Nat.succ_pos i)) h)] at hsum
  simp only [↓reduceIte, one_mul, Nat.sub_zero] at hsum
  refine hsum.congr' ?_
  filter_upwards [hℓ.eventually_ge_atTop (k + i)] with n hn
  rw [mutationWeight_of_le hik hn]

-- For `κ ≥ 2`, `0 ≤ q ≤ 1` and `k < i`: `M(i, k) ≤ ∑_{i - k ≤ b ≤ i} (i p)^b / b!` with
-- `p = q / (κ - 1)`.
private theorem mutationWeight_le_of_lt (hκ : 2 ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) {i k : ℕ}
    (hki : k < i) :
    mutationWeight κ ℓ q i k ≤ ∑ b ∈ Finset.range (i + 1),
      if i - k ≤ b then ((i : ℝ) * (q / ((κ : ℝ) - 1))) ^ b / b.factorial else 0 := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  set p : ℝ := q / ((κ : ℝ) - 1) with hp
  have hp0 : 0 ≤ p := div_nonneg hq0 (by linarith)
  have hp1 : p ≤ 1 := by
    rw [hp, div_le_one (by linarith)]
    linarith
  unfold mutationWeight
  refine Finset.sum_le_sum fun b hb => ?_
  have hb' := Finset.mem_range.1 hb
  split_ifs with hib
  · calc ∑ c ∈ Finset.range (ℓ - i + 1), (if i - b + c = k then
            ((i.choose b * p ^ b * (1 - p) ^ (i - b)) *
              ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) : ℝ) else 0)
        ≤ ∑ c ∈ Finset.range (ℓ - i + 1), (i.choose b * p ^ b * (1 - p) ^ (i - b)) *
              ((ℓ - i).choose c * q ^ c * (1 - q) ^ (ℓ - i - c)) :=
          Finset.sum_le_sum fun c _ => by
            split_ifs
            · exact le_rfl
            · exact mutation_term_nonneg hκ hq0 hq1 i b c
      _ = i.choose b * p ^ b * (1 - p) ^ (i - b) := by
          rw [← Finset.mul_sum, sum_binomial_weights, mul_one]
      _ ≤ i.choose b * p ^ b := by
          have h1 : (1 - p) ^ (i - b) ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
          have h2 : 0 ≤ (i.choose b : ℝ) * p ^ b := by positivity
          nlinarith
      _ ≤ ((i : ℝ) ^ b / b.factorial) * p ^ b :=
          mul_le_mul_of_nonneg_right (Nat.choose_le_pow_div b i) (pow_nonneg hp0 b)
      _ = ((i : ℝ) * p) ^ b / b.factorial := by rw [mul_pow]; ring
  · refine le_of_eq (Finset.sum_eq_zero fun c _ => ?_)
    rw [ite_eq_right (by omega)]

-- For `κ ≥ 2` and `qₙ ∈ [0, 1]` with `qₙ → 0` and `ℓₙ qₙ ≤ A`, the back-mutation weights
-- `M(i, k)`, `k < i ≤ ℓₙ`, vanish uniformly in `i`.
private theorem eventually_mutationWeight_le (hκ : 2 ≤ κ) {ℓ : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (hq0 : Tendsto q atTop (𝓝 0)) {A : ℝ}
    (hA : ∀ n, (ℓ n : ℝ) * q n ≤ A) (k : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ i, k < i → i ≤ ℓ n → mutationWeight κ (ℓ n) (q n) i k ≤ ε := by
  have hκ1 : (1 : ℝ) ≤ (κ : ℝ) - 1 := by
    have : (2 : ℝ) ≤ κ := by exact_mod_cast hκ
    linarith
  have hA0 : 0 ≤ A := le_trans (mul_nonneg (Nat.cast_nonneg _) (hq 0).1) (hA 0)
  set g : ℕ → ℝ := fun b => A ^ b / b.factorial with hg
  have hg0 : ∀ b, 0 ≤ g b := fun b => by positivity
  have hgs : Summable g := Real.summable_pow_div_factorial A
  obtain ⟨M0, hM0⟩ := eventually_atTop.1 ((tendsto_sum_nat_add g).eventually
    (ge_mem_nhds hε))
  have hq' : ∀ᶠ n in atTop, ((k + M0 : ℕ) : ℝ) * q n * Real.exp A ≤ ε := by
    have h : Tendsto (fun n => ((k + M0 : ℕ) : ℝ) * q n * Real.exp A) atTop (𝓝 0) := by
      simpa using (hq0.const_mul (((k + M0 : ℕ) : ℝ))).mul_const (Real.exp A)
    exact h.eventually (ge_mem_nhds hε)
  filter_upwards [hq'] with n hn i hki hiℓ
  set x : ℝ := (i : ℝ) * (q n / ((κ : ℝ) - 1)) with hx
  have hp0 : 0 ≤ q n / ((κ : ℝ) - 1) := div_nonneg (hq n).1 (by linarith)
  have hpq : q n / ((κ : ℝ) - 1) ≤ q n := div_le_self (hq n).1 hκ1
  have hx0 : 0 ≤ x := mul_nonneg (Nat.cast_nonneg _) hp0
  have hxi : x ≤ (i : ℝ) * q n := mul_le_mul_of_nonneg_left hpq (Nat.cast_nonneg _)
  have hxA : x ≤ A := hxi.trans ((mul_le_mul_of_nonneg_right (by exact_mod_cast hiℓ)
    (hq n).1).trans (hA n))
  refine (mutationWeight_le_of_lt hκ (hq n).1 (hq n).2 hki).trans ?_
  by_cases hM : M0 ≤ i - k
  · -- every surviving term is a term of the tail of the exponential series of `A`
    calc ∑ b ∈ Finset.range (i + 1), (if i - k ≤ b then x ^ b / b.factorial else 0)
        ≤ ∑ b ∈ Finset.range (i + 1), (if M0 ≤ b then g b else 0) :=
          Finset.sum_le_sum fun b _ => by
            split_ifs with h1 h2
            · exact div_le_div_of_nonneg_right (pow_le_pow_left₀ hx0 hxA b) (by positivity)
            · omega
            · exact hg0 b
            · exact le_rfl
      _ = ∑ j ∈ Finset.range (i + 1 - M0), g (j + M0) := by
          rw [← Finset.sum_filter, Finset.range_eq_Ico]
          rw [show (Finset.Ico 0 (i + 1)).filter (fun b => M0 ≤ b) = Finset.Ico M0 (i + 1) by
            ext b; simp only [Finset.mem_filter, Finset.mem_Ico]; omega]
          rw [Finset.sum_Ico_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by rw [add_comm]
      _ ≤ ∑' j, g (j + M0) :=
          ((summable_nat_add_iff M0).2 hgs).sum_le_tsum _ fun j _ => hg0 _
      _ ≤ ε := hM0 M0 le_rfl
  · -- `i < k + M0`, so `x ≤ (k + M0) q` is small
    push Not at hM
    calc ∑ b ∈ Finset.range (i + 1), (if i - k ≤ b then x ^ b / b.factorial else 0)
        ≤ ∑ b ∈ Finset.range (i + 1), (if 1 ≤ b then x ^ b / b.factorial else 0) :=
          Finset.sum_le_sum fun b _ => by
            split_ifs with h1 h2
            · exact le_rfl
            · omega
            · positivity
            · exact le_rfl
      _ = ∑ j ∈ Finset.range i, x ^ (j + 1) / (j + 1).factorial := by
          rw [Finset.sum_range_succ']
          simp
      _ ≤ ∑ j ∈ Finset.range i, x * (x ^ j / j.factorial) :=
          Finset.sum_le_sum fun j _ => by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul, mul_comm (x ^ j) x, mul_div_assoc]
            refine mul_le_mul_of_nonneg_left ?_ hx0
            rw [div_le_div_iff₀ (by positivity) (by positivity)]
            have h0 : (0 : ℝ) ≤ x ^ j * j.factorial := by positivity
            have h1 : (1 : ℝ) ≤ ((j + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos j
            nlinarith [mul_le_mul_of_nonneg_left h1 h0]
      _ ≤ x * Real.exp x := by
          rw [← Finset.mul_sum]
          exact mul_le_mul_of_nonneg_left (Real.sum_le_exp_of_nonneg hx0 i) hx0
      _ ≤ ((k + M0 : ℕ) : ℝ) * q n * Real.exp A := by
          have hi : (i : ℝ) ≤ ((k + M0 : ℕ) : ℝ) := by exact_mod_cast (by omega : i ≤ k + M0)
          have h1 : x ≤ ((k + M0 : ℕ) : ℝ) * q n :=
            hxi.trans (mul_le_mul_of_nonneg_right hi (hq n).1)
          exact mul_le_mul h1 (Real.exp_le_exp.2 hxA) (Real.exp_pos _).le
            (mul_nonneg (Nat.cast_nonneg _) (hq n).1)
      _ ≤ ε := hn

/-- **Long-genome limit of the class mutation matrix.** Let `κ ≥ 2` and `a ≥ 0`, and let
`ℓₙ → ∞` and `qₙ ∈ [0, 1]` with `qₙ → 0` and `ℓₙ qₙ → a`. Let `Mₙ` be the class mutation matrix
with parameters `κ`, `ℓₙ`, `qₙ`, with `Mₙ(i, k)` read as `0` when `i > ℓₙ` or `k > ℓₙ`. Then:
* forward mutations become Poisson(`a`): `Mₙ(i, k) → e^{-a} a^{k-i} / (k-i)!` for all `i ≤ k`;
* back mutations vanish, uniformly in the parent class: for every `k` and every `ε > 0`,
  eventually `Mₙ(i, k) ≤ ε` for every `i` with `k < i ≤ ℓₙ`.

Dalmau (2017), Section 2, states that in this regime, with `a > 0` and `q ∈ (0, 1)`, `M`
converges to `M∞(i, k) = e^{-a} a^{k-i} / (k-i)!` for `k ≥ i` and `M∞(i, k) = 0` for `k < i`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the infinite mutation matrix `M∞`); the proof uses
`ProbabilityTheory.tendsto_binomial_real_singleton_poisson`. -/
theorem tendsto_mutationMatrix (hκ : 2 ≤ κ) (ha : 0 ≤ a) {ℓ : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1) (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) :
    (∀ i k, i ≤ k → Tendsto (fun n => if h : i < ℓ n + 1 ∧ k < ℓ n + 1 then
      mutationMatrix κ (ℓ n) (q n) ⟨i, h.1⟩ ⟨k, h.2⟩ else 0) atTop
      (𝓝 (Real.exp (-a) * a ^ (k - i) / (k - i).factorial))) ∧
    ∀ k, ∀ ε > 0, ∀ᶠ n in atTop, ∀ i (hi : i < ℓ n + 1) (hk : k < ℓ n + 1), k < i →
      mutationMatrix κ (ℓ n) (q n) ⟨i, hi⟩ ⟨k, hk⟩ ≤ ε := by
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ hℓq).exists_norm_le
  have hA' : ∀ n, (ℓ n : ℝ) * q n ≤ A := fun n =>
    le_trans (Real.le_norm_self _) (hA _ ⟨n, rfl⟩)
  refine ⟨fun i k hik => ?_, fun k ε hε => ?_⟩
  · refine (tendsto_mutationWeight (κ := κ) ha hq hℓ hq0 hℓq hik).congr' ?_
    filter_upwards [hℓ.eventually_ge_atTop k] with n hn
    have h : i < ℓ n + 1 ∧ k < ℓ n + 1 := ⟨by omega, by omega⟩
    rw [dite_eq_left h, mutationMatrix_eq_weight]
  · filter_upwards [eventually_mutationWeight_le hκ hq hq0 hA' k hε] with n hn i hi hk hki
    rw [mutationMatrix_eq_weight]
    exact hn i hki (by omega)

-- The limit of the finite stationary points: let `a > 0` and let `f` be positive with
-- `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`. A summable `y ≥ 0` and a number `φ ≥ f(0) e^{-a}`
-- satisfying the limit equations and the mass identity `φ = ∑ yᵢ f(i) + (1 - ∑ yᵢ)` give `y = 0`
-- below the threshold, and a stationary probability vector with `y 0 > 0` above it.
private theorem limit_eq (ha : 0 < a) (hf0 : ∀ k, 0 < f k) (hmax : ∀ k, 0 < k → f k < f 0)
    (hlim : Tendsto f atTop (𝓝 1)) {y : ℕ → ℝ} {φ : ℝ} (hy0 : ∀ k, 0 ≤ y k)
    (hys : Summable y) (hφ : f 0 * Real.exp (-a) ≤ φ)
    (heq : ∀ k, φ * y k = ∑ i ∈ Finset.range (k + 1), y i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial))
    (hmass : φ = ∑' i, y i * f i + (1 - ∑' i, y i)) :
    (f 0 * Real.exp (-a) < 1 → y = 0) ∧
      (1 < f 0 * Real.exp (-a) → IsStationaryProb f a y ∧ 0 < y 0) := by
  classical
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hyf := summable_norm_mul_of_abs_le hys hy0 hB
  -- the summed limit equations
  have hsum : φ * ∑' i, y i = ∑' i, y i * f i := by
    have h1 := hasSum_conv_poisson ha.le hyf
    simp only [← heq] at h1
    exact (hys.hasSum.mul_left φ).unique h1
  have hprod : (1 - ∑' i, y i) * (φ - 1) = 0 := by
    rw [← hsum] at hmass
    linarith
  -- a nonzero `y` has a leading index `K` with `φ = f(K) e^{-a}`
  have hlead : ∀ hex : ∃ k, y k ≠ 0, φ = f (Nat.find hex) * Real.exp (-a) := by
    intro hex
    have hzero : ∀ k < Nat.find hex, y k = 0 := fun k hk => by
      by_contra h
      exact Nat.find_min hex hk h
    have hpos : 0 < y (Nat.find hex) := lt_of_le_of_ne (hy0 _) (Ne.symm (Nat.find_spec hex))
    have h := heq (Nat.find hex)
    rw [Finset.sum_range_succ, Finset.sum_eq_zero fun j hj => by
      rw [hzero j (Finset.mem_range.1 hj)]; ring] at h
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one, zero_add] at h
    have h' : y (Nat.find hex) * φ = y (Nat.find hex) * (f (Nat.find hex) * Real.exp (-a)) := by
      linarith
    exact mul_left_cancel₀ hpos.ne' h'
  -- with `∑ y = 1`, `y` is a stationary probability vector
  have hstat : ∑' i, y i = 1 → IsStationaryProb f a y := by
    intro h1
    have hmean : ∑' i, y i * f i = φ := by rw [hmass, h1]; ring
    refine ⟨hy0, h1 ▸ hys.hasSum, fun k => ?_⟩
    rw [infiniteField, hmean, ← heq k]
    ring
  have hle : ∀ k, f k ≤ f 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]
    · exact (hmax k hk).le
  refine ⟨fun hlt => ?_, fun hgt => ?_⟩
  · by_contra hne
    have hex : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      exact hne (funext h)
    have hφK := hlead hex
    have hφ1 : φ < 1 := by
      rw [hφK]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (hle _) (Real.exp_pos _).le) hlt
    have h1 : ∑' i, y i = 1 := by
      have := hprod
      rcases mul_eq_zero.1 this with h | h
      · linarith
      · linarith
    obtain ⟨i, -, -, -, hmeani, hgei, -⟩ := isStationaryProb_leading ha hf0 hlim (hstat h1)
    have hmean : ∑' i, y i * f i = φ := by rw [hmass, h1]; ring
    linarith
  · have hex : ∃ k, y k ≠ 0 := by
      by_contra h
      push Not at h
      have hy : y = 0 := funext h
      simp [hy] at hmass
      linarith
    have hφK := hlead hex
    have hK : Nat.find hex = 0 := by
      by_contra hK
      have := hmax _ (Nat.pos_of_ne_zero hK)
      have : f (Nat.find hex) * Real.exp (-a) < f 0 * Real.exp (-a) :=
        mul_lt_mul_of_pos_right this (Real.exp_pos _)
      linarith
    have h1 : ∑' i, y i = 1 := by
      rcases mul_eq_zero.1 hprod with h | h
      · linarith
      · linarith
    refine ⟨hstat h1, ?_⟩
    have := Nat.find_spec hex
    rw [hK] at this
    exact lt_of_le_of_ne (hy0 0) (Ne.symm this)

private theorem mutationWeight_nonneg (hκ : 2 ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (i k : ℕ) :
    0 ≤ mutationWeight κ ℓ q i k :=
  Finset.sum_nonneg fun b _ => Finset.sum_nonneg fun c _ => by
    split_ifs
    · exact mutation_term_nonneg hκ hq0 hq1 i b c
    · exact le_rfl

-- Let `κ ≥ 2`, `a ≥ 0`, `|f| ≤ B`, `ℓₙ → ∞` and `qₙ ∈ [0, 1]` with `qₙ → 0` and `ℓₙ qₙ → a`.
-- For `Xₙ ≥ 0` with `∑_{i ≤ ℓₙ} Xₙ,ᵢ ≤ 1` converging coordinatewise to `y`:
-- `∑_{i ≤ ℓₙ} Xₙ,ᵢ f(i) M(i, k) → ∑_{i ≤ k} yᵢ f(i) e^{-a} a^{k-i}/(k-i)!`.
private theorem tendsto_sum_mutationWeight (hκ : 2 ≤ κ) (ha : 0 ≤ a) {B : ℝ}
    (hB : ∀ k, |f k| ≤ B) {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : ∀ n, 0 ≤ q n ∧ q n ≤ 1)
    (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) {X : ℕ → ℕ → ℝ} {y : ℕ → ℝ}
    (hX0 : ∀ n i, 0 ≤ X n i) (hX1 : ∀ n, ∑ i ∈ Finset.range (ℓ n + 1), X n i ≤ 1)
    (hX : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (y i))) (k : ℕ) :
    Tendsto (fun n => ∑ i ∈ Finset.range (ℓ n + 1),
      X n i * (f i * mutationWeight κ (ℓ n) (q n) i k)) atTop
      (𝓝 (∑ i ∈ Finset.range (k + 1), y i * f i *
        (Real.exp (-a) * a ^ (k - i) / (k - i).factorial))) := by
  have hM0 : ∀ n i k, 0 ≤ mutationWeight κ (ℓ n) (q n) i k := fun n i k =>
    mutationWeight_nonneg hκ (hq n).1 (hq n).2 i k
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ hℓq).exists_norm_le
  have hA' : ∀ n, (ℓ n : ℝ) * q n ≤ A := fun n =>
    le_trans (Real.le_norm_self _) (hA _ ⟨n, rfl⟩)
  have hmain : Tendsto (fun n => ∑ i ∈ Finset.range (k + 1),
      X n i * (f i * mutationWeight κ (ℓ n) (q n) i k)) atTop
      (𝓝 (∑ i ∈ Finset.range (k + 1), y i * f i *
        (Real.exp (-a) * a ^ (k - i) / (k - i).factorial))) := by
    refine tendsto_finsetSum _ fun i hi => ?_
    have := (hX i).mul ((tendsto_mutationWeight (κ := κ) ha hq hℓ hq0 hℓq
      (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).const_mul (f i))
    simpa only [mul_assoc] using this
  have hrem : Tendsto (fun n => ∑ i ∈ Finset.Ico (k + 1) (ℓ n + 1),
      X n i * (f i * mutationWeight κ (ℓ n) (q n) i k)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hB1 : 0 < |B| + 1 := by positivity
    have hε' : 0 < ε / (2 * (|B| + 1)) := div_pos hε (by positivity)
    obtain ⟨N, hN⟩ := eventually_atTop.1
      (eventually_mutationWeight_le hκ hq hq0 hA' k hε')
    refine ⟨N, fun n hn => ?_⟩
    rw [Real.dist_eq, sub_zero]
    calc |∑ i ∈ Finset.Ico (k + 1) (ℓ n + 1), X n i * (f i * mutationWeight κ (ℓ n) (q n) i k)|
        ≤ ∑ i ∈ Finset.Ico (k + 1) (ℓ n + 1),
            |X n i * (f i * mutationWeight κ (ℓ n) (q n) i k)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.Ico (k + 1) (ℓ n + 1), X n i * ((|B| + 1) * (ε / (2 * (|B| + 1)))) :=
          Finset.sum_le_sum fun i hi => by
            have hi' := Finset.mem_Ico.1 hi
            rw [abs_mul, abs_of_nonneg (hX0 n i), abs_mul, abs_of_nonneg (hM0 n i k)]
            refine mul_le_mul_of_nonneg_left ?_ (hX0 n i)
            exact mul_le_mul ((hB i).trans (by linarith [le_abs_self B]))
              (hN n hn i (by omega) (by omega)) (hM0 n i k) hB1.le
      _ = (∑ i ∈ Finset.Ico (k + 1) (ℓ n + 1), X n i) * (ε / 2) := by
          rw [← Finset.sum_mul]
          congr 1
          field_simp
      _ ≤ 1 * (ε / 2) := by
          refine mul_le_mul_of_nonneg_right ?_ (by linarith)
          exact (Finset.sum_le_sum_of_subset_of_nonneg
            (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2)
            fun i _ _ => hX0 n i).trans (hX1 n)
      _ < ε := by linarith
  have h := hmain.add hrem
  rw [add_zero] at h
  refine h.congr' ?_
  filter_upwards [hℓ.eventually_ge_atTop k] with n hn
  rw [← Finset.sum_range_add_sum_Ico _ (by omega : k + 1 ≤ ℓ n + 1)]

-- Let `κ ≥ 2`, `a ≥ 0`, `f` positive with `f(k) < f(0)` for `k ≥ 1` and `f(k) → 1`, `ℓₙ → ∞`
-- and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. Properties of a coordinatewise limit `(y, φ)`
-- of the finite stationary points (extended by zero) and of their mean fitnesses.
private theorem limit_props (hκ : 2 ≤ κ) (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1)) {ℓ : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : ∀ n, 0 < q n ∧ q n < 1) (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a))
    {xs : ∀ n, Fin (ℓ n + 1) → ℝ} (hxs0 : ∀ n i, 0 ≤ xs n i) (hxs1 : ∀ n, ∑ i, xs n i = 1)
    (hxs : ∀ n, replicatorMutatorField (fun _ (i : Fin _) => f i)
      (mutationMatrix κ (ℓ n) (q n)) (xs n) = 0)
    {y : ℕ → ℝ} {φ : ℝ}
    (hy : ∀ k, Tendsto (fun n => if h : k < ℓ n + 1 then xs n ⟨k, h⟩ else 0) atTop (𝓝 (y k)))
    (hφ : Tendsto (fun n => ∑ i, xs n i * f i) atTop (𝓝 φ)) :
    (∀ k, 0 ≤ y k) ∧ Summable y ∧ f 0 * Real.exp (-a) ≤ φ ∧
      (∀ k, φ * y k = ∑ i ∈ Finset.range (k + 1), y i * f i *
        (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) ∧
      φ = ∑' i, y i * f i + (1 - ∑' i, y i) := by
  classical
  set X : ℕ → ℕ → ℝ := fun n k => if h : k < ℓ n + 1 then xs n ⟨k, h⟩ else 0 with hX
  have hX0 : ∀ n k, 0 ≤ X n k := fun n k => by
    simp only [hX]
    split_ifs
    · exact hxs0 n _
    · exact le_rfl
  have hle : ∀ k, f k ≤ f 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]
    · exact (hmax k hk).le
  -- sums over the classes as sums over `range`, and beyond
  have hfin : ∀ n (g : ℕ → ℝ), ∑ i, xs n i * g i =
      ∑ i ∈ Finset.range (ℓ n + 1), X n i * g i := by
    intro n g
    rw [← Fin.sum_univ_eq_sum_range (fun i => X n i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hX, dite_eq_left i.isLt, Fin.eta]
  have hbeyond : ∀ n (g : ℕ → ℝ) M, ℓ n + 1 ≤ M →
      ∑ i ∈ Finset.range M, X n i * g i = ∑ i ∈ Finset.range (ℓ n + 1), X n i * g i := by
    intro n g M hM
    rw [← Finset.sum_range_add_sum_Ico _ hM, add_eq_left]
    refine Finset.sum_eq_zero fun i hi => ?_
    have : ¬ i < ℓ n + 1 := by have := (Finset.mem_Ico.1 hi).1; omega
    simp only [hX, dite_eq_right this, zero_mul]
  have hpart : ∀ n N, ∑ i ∈ Finset.range N, X n i ≤ 1 := by
    intro n N
    have h1 := hbeyond n (fun _ => 1) (N + (ℓ n + 1)) (by omega)
    have h2 := hfin n (fun _ => 1)
    simp only [mul_one] at h1 h2
    rw [hxs1 n] at h2
    calc ∑ i ∈ Finset.range N, X n i ≤ ∑ i ∈ Finset.range (N + (ℓ n + 1)), X n i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono (by omega))
            fun i _ _ => hX0 n i
      _ = 1 := by rw [h1, ← h2]
  -- the stationarity equations
  have hstat : ∀ n k, k < ℓ n + 1 → (∑ i, xs n i * f i) * X n k =
      ∑ i ∈ Finset.range (ℓ n + 1), X n i * (f i * mutationWeight κ (ℓ n) (q n) i k) := by
    intro n k hk
    have h := congrFun (hxs n) ⟨k, hk⟩
    simp only [replicatorMutatorField, meanFitness, Pi.zero_apply, mutationMatrix_eq_weight] at h
    rw [← hfin n (fun i => f i * mutationWeight κ (ℓ n) (q n) i k)]
    have hXk : X n k = xs n ⟨k, hk⟩ := by simp only [hX, dite_eq_left hk]
    rw [hXk]
    have h2 : ∑ i, xs n i * f i * mutationWeight κ (ℓ n) (q n) i k =
        ∑ i, xs n i * (f i * mutationWeight κ (ℓ n) (q n) i k) :=
      Finset.sum_congr rfl fun i _ => by ring
    linarith
  have hq' : ∀ n, 0 ≤ q n ∧ q n ≤ 1 := fun n => ⟨(hq n).1.le, (hq n).2.le⟩
  have hM0 : ∀ n i k, 0 ≤ mutationWeight κ (ℓ n) (q n) i k := fun n i k =>
    mutationWeight_nonneg hκ (hq n).1.le (hq n).2.le i k
  -- (i) nonnegativity and summability
  have hy0 : ∀ k, 0 ≤ y k := fun k => ge_of_tendsto' (hy k) fun n => hX0 n k
  have hypart : ∀ N, ∑ i ∈ Finset.range N, y i ≤ 1 := fun N =>
    le_of_tendsto' (tendsto_finsetSum _ fun i _ => hy i) fun n => hpart n N
  have hys : Summable y := summable_of_sum_range_le hy0 hypart
  refine ⟨hy0, hys, ?_, ?_, ?_⟩
  · -- (ii) `φ ≥ f(0) e^{-a}`
    have hbound : ∀ n, f 0 * mutationWeight κ (ℓ n) (q n) 0 0 ≤ ∑ i, xs n i * f i := by
      intro n
      obtain ⟨-, xs', -, huniq, hpos, -⟩ := eigen_finite_model hκ (hq n).1 (hq n).2
        (f := fun i : Fin (ℓ n + 1) => f i) fun i => hf0 i
      have hx : xs n = xs' := huniq _ (hxs0 n) (hxs1 n) (hxs n)
      have hX0pos : 0 < X n 0 := by
        simp only [hX, dite_eq_left (Nat.succ_pos (ℓ n)), hx]
        exact hpos _
      have h := hstat n 0 (Nat.succ_pos _)
      have hge : X n 0 * (f 0 * mutationWeight κ (ℓ n) (q n) 0 0) ≤
          ∑ i ∈ Finset.range (ℓ n + 1), X n i * (f i * mutationWeight κ (ℓ n) (q n) i 0) :=
        Finset.single_le_sum (f := fun i => X n i * (f i * mutationWeight κ (ℓ n) (q n) i 0))
          (fun i _ => mul_nonneg (hX0 n i) (mul_nonneg (hf0 i).le (hM0 n i 0)))
          (Finset.mem_range.2 (Nat.succ_pos _))
      rw [← h] at hge
      nlinarith
    have hM00 := tendsto_mutationWeight (κ := κ) ha hq' hℓ hq0 hℓq (le_refl 0)
    simp only [Nat.sub_self, pow_zero, Nat.factorial_zero, Nat.cast_one, div_one,
      mul_one] at hM00
    exact le_of_tendsto_of_tendsto' (hM00.const_mul (f 0)) hφ hbound
  · -- (iii) the limit equations
    intro k
    have hB : ∀ i, |f i| ≤ f 0 := fun i => by rw [abs_of_pos (hf0 i)]; exact hle i
    have hpart' : ∀ n, ∑ i ∈ Finset.range (ℓ n + 1), X n i ≤ 1 := fun n => hpart n _
    have hnum := tendsto_sum_mutationWeight hκ ha hB hq' hℓ hq0 hℓq hX0 hpart' hy k
    have hlhs : Tendsto (fun n => (∑ i, xs n i * f i) * X n k) atTop (𝓝 (φ * y k)) :=
      hφ.mul (hy k)
    have heq : ∀ᶠ n in atTop, (∑ i, xs n i * f i) * X n k = ∑ i ∈ Finset.range (ℓ n + 1),
        X n i * (f i * mutationWeight κ (ℓ n) (q n) i k) := by
      filter_upwards [hℓ.eventually_ge_atTop k] with n hn
      exact hstat n k (by omega)
    exact tendsto_nhds_unique (hlhs.congr' heq) hnum
  · -- (iv) the mass identity
    obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
    have hyf : Summable fun i => y i * f i :=
      (summable_norm_mul_of_abs_le hys hy0 hB).of_norm
    refine eq_of_forall_dist_le fun ε hε => ?_
    obtain ⟨N0, hN0⟩ := eventually_atTop.1 (Metric.tendsto_atTop.1 hlim ε hε |> fun ⟨N, hN⟩ =>
      eventually_atTop.2 ⟨N, fun n hn => (hN n hn).le⟩)
    -- for `N ≥ N0`, the finite-`n` identity holds up to `ε`
    have hfinite : ∀ N, N0 ≤ N → ∀ n, |(∑ i, xs n i * f i) -
        ∑ i ∈ Finset.range N, X n i * f i - (1 - ∑ i ∈ Finset.range N, X n i)| ≤ ε := by
      intro N hN n
      set M := N + (ℓ n + 1) with hM
      have h1 : ∑ i, xs n i * f i = ∑ i ∈ Finset.range M, X n i * f i := by
        rw [hfin n f, hbeyond n f M (by omega)]
      have h2 : (1 : ℝ) = ∑ i ∈ Finset.range M, X n i := by
        have := hbeyond n (fun _ => 1) M (by omega)
        have h3 := hfin n (fun _ => 1)
        simp only [mul_one] at this h3
        rw [this, ← h3, hxs1 n]
      rw [h1, h2, ← Finset.sum_range_add_sum_Ico _ (by omega : N ≤ M),
        ← Finset.sum_range_add_sum_Ico (fun i => X n i) (by omega : N ≤ M)]
      have h4 : ∑ i ∈ Finset.range N, X n i * f i + ∑ i ∈ Finset.Ico N M, X n i * f i -
          ∑ i ∈ Finset.range N, X n i * f i -
          (∑ i ∈ Finset.range N, X n i + ∑ i ∈ Finset.Ico N M, X n i -
            ∑ i ∈ Finset.range N, X n i) = ∑ i ∈ Finset.Ico N M, X n i * (f i - 1) := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib]
        ring
      rw [h4]
      calc |∑ i ∈ Finset.Ico N M, X n i * (f i - 1)|
          ≤ ∑ i ∈ Finset.Ico N M, |X n i * (f i - 1)| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ i ∈ Finset.Ico N M, X n i * ε := Finset.sum_le_sum fun i hi => by
            rw [abs_mul, abs_of_nonneg (hX0 n i)]
            refine mul_le_mul_of_nonneg_left ?_ (hX0 n i)
            have := hN0 i (le_trans hN (Finset.mem_Ico.1 hi).1)
            rwa [Real.dist_eq] at this
        _ ≤ 1 * ε := by
            rw [← Finset.sum_mul]
            refine mul_le_mul_of_nonneg_right ?_ hε.le
            calc ∑ i ∈ Finset.Ico N M, X n i ≤ ∑ i ∈ Finset.range M, X n i :=
                  Finset.sum_le_sum_of_subset_of_nonneg
                    (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2)
                    fun i _ _ => hX0 n i
              _ ≤ 1 := hpart n M
        _ = ε := one_mul ε
    -- pass to the limit in `n`, then in `N`
    have hlimN : ∀ N, N0 ≤ N → |φ - ∑ i ∈ Finset.range N, y i * f i -
        (1 - ∑ i ∈ Finset.range N, y i)| ≤ ε := by
      intro N hN
      have hT : Tendsto (fun n => |(∑ i, xs n i * f i) - ∑ i ∈ Finset.range N, X n i * f i -
          (1 - ∑ i ∈ Finset.range N, X n i)|) atTop
          (𝓝 |φ - ∑ i ∈ Finset.range N, y i * f i - (1 - ∑ i ∈ Finset.range N, y i)|) := by
        refine ((hφ.sub (tendsto_finsetSum _ fun i _ => (hy i).mul_const (f i))).sub
          (tendsto_const_nhds.sub (tendsto_finsetSum _ fun i _ => hy i))).abs
      exact le_of_tendsto' hT fun n => hfinite N hN n
    have hT : Tendsto (fun N => |φ - ∑ i ∈ Finset.range N, y i * f i -
        (1 - ∑ i ∈ Finset.range N, y i)|) atTop
        (𝓝 |φ - ∑' i, y i * f i - (1 - ∑' i, y i)|) :=
      (((tendsto_const_nhds.sub hyf.hasSum.tendsto_sum_nat).sub
        (tendsto_const_nhds.sub hys.hasSum.tendsto_sum_nat))).abs
    rw [Real.dist_eq]
    have := le_of_tendsto hT (eventually_atTop.2 ⟨N0, hlimN⟩)
    calc |φ - (∑' i, y i * f i + (1 - ∑' i, y i))|
        = |φ - ∑' i, y i * f i - (1 - ∑' i, y i)| := by ring_nf
      _ ≤ ε := this

/-- **Error threshold for the equilibria of Eigen's model in the long-genome limit.** Let `κ ≥ 2`,
`a > 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) < f(0)` for every `k ≥ 1` and
`f(k) → 1`. Let `ℓₙ → ∞` and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`, and for every `n` let
`x*ₙ` have nonnegative entries summing to one and be a zero of Eigen's vector field for the classes
`{0, …, ℓₙ}`, the fitnesses `f(0), …, f(ℓₙ)` and the class mutation matrix with parameters `κ`,
`ℓₙ`, `qₙ`; write `x*ₙ,ₖ = 0` for `k > ℓₙ`. Then for every `k`:
* if `f(0) e^{-a} < 1`, then `x*ₙ,ₖ → 0`;
* if `f(0) e^{-a} > 1`, then `x*ₙ,ₖ → ρₖ`, where `ρ` is a stationary probability vector of the
  infinite class system with `ρ₀ > 0`.

Dalmau (2017), Theorem 3.3, states the first case for `f(0) e^{-a} ≤ 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Theorem 3.3 and its proof in Section 6. -/
theorem tendsto_eigen_stationary (hκ : 2 ≤ κ) (ha : 0 < a) (hf0 : ∀ k, 0 < f k)
    (hmax : ∀ k, 0 < k → f k < f 0) (hlim : Tendsto f atTop (𝓝 1)) {ℓ : ℕ → ℕ} {q : ℕ → ℝ}
    (hq : ∀ n, 0 < q n ∧ q n < 1) (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a))
    {xs : ∀ n, Fin (ℓ n + 1) → ℝ} (hxs0 : ∀ n i, 0 ≤ xs n i) (hxs1 : ∀ n, ∑ i, xs n i = 1)
    (hxs : ∀ n, replicatorMutatorField (fun _ (i : Fin _) => f i)
      (mutationMatrix κ (ℓ n) (q n)) (xs n) = 0) :
    (f 0 * Real.exp (-a) < 1 → ∀ k,
      Tendsto (fun n => if h : k < ℓ n + 1 then xs n ⟨k, h⟩ else 0) atTop (𝓝 0)) ∧
    (1 < f 0 * Real.exp (-a) → ∃ ρ : ℕ → ℝ, IsStationaryProb f a ρ ∧ 0 < ρ 0 ∧ ∀ k,
      Tendsto (fun n => if h : k < ℓ n + 1 then xs n ⟨k, h⟩ else 0) atTop (𝓝 (ρ k))) := by
  classical
  set X : ℕ → ℕ → ℝ := fun n k => if h : k < ℓ n + 1 then xs n ⟨k, h⟩ else 0 with hX
  set Φ : ℕ → ℝ := fun n => ∑ i, xs n i * f i with hΦ
  have hle : ∀ k, f k ≤ f 0 := fun k => by
    rcases Nat.eq_zero_or_pos k with hk | hk
    · rw [hk]
    · exact (hmax k hk).le
  set K : Set ((ℕ → ℝ) × ℝ) := (Set.univ.pi fun _ : ℕ => Set.Icc (0 : ℝ) 1) ×ˢ
    Set.Icc (0 : ℝ) (f 0) with hK_def
  have hK : IsCompact K := (isCompact_univ_pi fun _ => isCompact_Icc).prod isCompact_Icc
  have hmem : ∀ n, ((fun k => X n k), Φ n) ∈ K := by
    intro n
    refine ⟨fun k _ => ?_, ?_, ?_⟩
    · simp only [hX]
      split_ifs with h
      · exact ⟨hxs0 n _, (hxs1 n) ▸ Finset.single_le_sum (fun i _ => hxs0 n i)
          (Finset.mem_univ _)⟩
      · exact ⟨le_rfl, zero_le_one⟩
    · change 0 ≤ ∑ i, xs n i * f i
      exact Finset.sum_nonneg fun i _ => mul_nonneg (hxs0 n i) (hf0 i).le
    · change ∑ i, xs n i * f i ≤ f 0
      calc ∑ i, xs n i * f i ≤ ∑ i, xs n i * f 0 :=
            Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hle i) (hxs0 n i)
        _ = f 0 := by rw [← Finset.sum_mul, hxs1 n, one_mul]
  -- along a subsequence of any sequence of indices, `(X, Φ)` converges to a limit `(y, φ)`
  -- that satisfies the conclusions of `limit_eq`
  have hsub : ∀ ns : ℕ → ℕ, Tendsto ns atTop atTop → ∃ ms : ℕ → ℕ, ∃ y : ℕ → ℝ,
      (∀ k, Tendsto (fun m => X (ns (ms m)) k) atTop (𝓝 (y k))) ∧
      (f 0 * Real.exp (-a) < 1 → y = 0) ∧
      (1 < f 0 * Real.exp (-a) → IsStationaryProb f a y ∧ 0 < y 0) := by
    intro ns hns
    obtain ⟨⟨y, φ⟩, -, ms, hms, hlim'⟩ := hK.tendsto_subseq fun m => hmem (ns m)
    have hy : ∀ k, Tendsto (fun m => X (ns (ms m)) k) atTop (𝓝 (y k)) := fun k =>
      tendsto_pi_nhds.1 ((continuous_fst.tendsto _).comp hlim') k
    have hφ : Tendsto (fun m => Φ (ns (ms m))) atTop (𝓝 φ) :=
      (continuous_snd.tendsto _).comp hlim'
    have hnm : Tendsto (fun m => ns (ms m)) atTop atTop := hns.comp hms.tendsto_atTop
    obtain ⟨hy0, hys, hφge, heq, hmass⟩ := limit_props hκ ha.le hf0 hmax hlim
      (ℓ := fun m => ℓ (ns (ms m))) (q := fun m => q (ns (ms m))) (fun m => hq _)
      (hℓ.comp hnm) (hq0.comp hnm) (hℓq.comp hnm) (xs := fun m => xs (ns (ms m)))
      (fun m => hxs0 _) (fun m => hxs1 _) (fun m => hxs _) hy hφ
    exact ⟨ms, y, hy, limit_eq ha hf0 hmax hlim hy0 hys hφge heq hmass⟩
  refine ⟨fun hlt k => ?_, fun hgt => ?_⟩
  · refine tendsto_of_subseq_tendsto fun ns hns => ?_
    obtain ⟨ms, y, hy, hy0, -⟩ := hsub ns hns
    refine ⟨ms, ?_⟩
    have := hy k
    rwa [hy0 hlt] at this
  · have h0 : 0 ∈ recordSet f a := ⟨by linarith, fun j hj => hmax j hj⟩
    obtain ⟨ρ, ⟨hρ, -, hρ0⟩, huniq⟩ := existsUnique_isStationaryProb ha.le hf0 hlim h0
    refine ⟨ρ, hρ, hρ0, fun k => tendsto_of_subseq_tendsto fun ns hns => ?_⟩
    obtain ⟨ms, y, hy, -, hy1⟩ := hsub ns hns
    obtain ⟨hys, hy0⟩ := hy1 hgt
    have hyρ : y = ρ := huniq y ⟨hys, fun k hk => absurd hk (Nat.not_lt_zero k), hy0⟩
    refine ⟨ms, ?_⟩
    have := hy k
    rwa [hyρ] at this

/-! ### Convergence of the trajectories of the deterministic Moran model -/

-- Scheffé's lemma for sequences: let `Xₙ ≥ 0` with `∑ᵢ Xₙ,ᵢ = 1` converge coordinatewise to
-- `y ≥ 0` with `∑ᵢ yᵢ = 1`, and let `|gᵢ| ≤ B`. Then `∑ᵢ Xₙ,ᵢ gᵢ → ∑ᵢ yᵢ gᵢ`, since
-- `MeasureTheory.scheffe_lemma` for the counting measure gives `∑ᵢ |Xₙ,ᵢ - yᵢ| → 0`.
open MeasureTheory in
private theorem tendsto_tsum_mul_of_tendsto {X : ℕ → ℕ → ℝ} {y g : ℕ → ℝ} {B : ℝ}
    (hg : ∀ i, |g i| ≤ B) (hX0 : ∀ n i, 0 ≤ X n i) (hX1 : ∀ n, HasSum (X n) 1)
    (hy0 : ∀ i, 0 ≤ y i) (hy1 : HasSum y 1)
    (hX : ∀ i, Tendsto (fun n => X n i) atTop (𝓝 (y i))) :
    Tendsto (fun n => ∑' i, X n i * g i) atTop (𝓝 (∑' i, y i * g i)) := by
  have hmeas : ∀ z : ℕ → ℝ, AEStronglyMeasurable z Measure.count := fun z =>
    Measurable.of_discrete.aestronglyMeasurable
  have hnorm : ∀ z : ℕ → ℝ, Summable (fun i => |z i|) →
      eLpNorm z 1 Measure.count = ENNReal.ofReal (∑' i, |z i|) := by
    intro z hz
    rw [eLpNorm_one_eq_lintegral_eNorm (hmeas z), lintegral_count,
      ENNReal.ofReal_tsum_of_nonneg (fun i => abs_nonneg _) hz]
    exact tsum_congr fun i => Real.eNorm_eq_ofReal_abs (z i)
  have habs : ∀ z : ℕ → ℝ, (∀ i, 0 ≤ z i) → HasSum z 1 → eLpNorm z 1 Measure.count = 1 := by
    intro z hz0 hz1
    have hz : Summable fun i => |z i| := hz1.summable.congr fun i => (abs_of_nonneg (hz0 i)).symm
    rw [hnorm z hz, tsum_congr fun i => abs_of_nonneg (hz0 i), hz1.tsum_eq, ENNReal.ofReal_one]
  have hyabs : Summable fun i => |y i| :=
    hy1.summable.congr fun i => (abs_of_nonneg (hy0 i)).symm
  have hdabs : ∀ n, Summable fun i => |X n i - y i| := fun n =>
    ((hX1 n).summable.sub hy1.summable).abs
  have hS := scheffe_lemma (μ := Measure.count) (f := X) (g := y) (fun n => hmeas (X n))
    (memLp_one_iff_integrable.2 (integrable_count_iff.2 (by simpa using hyabs)))
    (Eventually.of_forall hX)
    (by simp only [habs _ (hX0 _) (hX1 _), habs y hy0 hy1]; exact tendsto_const_nhds)
  -- `∑ᵢ |Xₙ,ᵢ - yᵢ| → 0`
  have hD : Tendsto (fun n => ∑' i, |X n i - y i|) atTop (𝓝 0) := by
    have h := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hS
    simp only [Function.comp_def, ENNReal.toReal_zero] at h
    refine h.congr fun n => ?_
    rw [show X n - y = fun i => X n i - y i from rfl, hnorm _ (hdabs n),
      ENNReal.toReal_ofReal (tsum_nonneg fun i => abs_nonneg _)]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hg 0)
  have hXg : ∀ n, Summable fun i => X n i * g i := fun n =>
    Summable.of_norm <| ((hX1 n).summable.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun i => by
        rw [norm_mul, Real.norm_of_nonneg (hX0 n i), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg i) (hX0 n i)
  have hyg : Summable fun i => y i * g i :=
    Summable.of_norm <| (hy1.summable.mul_right B).of_nonneg_of_le (fun _ => norm_nonneg _)
      fun i => by
        rw [norm_mul, Real.norm_of_nonneg (hy0 i), Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (hg i) (hy0 i)
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun _ => norm_nonneg _) (fun n => ?_) (by simpa using hD.const_mul B)
  rw [← (hXg n).tsum_sub hyg, Real.norm_eq_abs]
  calc |∑' i, (X n i * g i - y i * g i)| ≤ ∑' i, B * |X n i - y i| := by
        rw [← Real.norm_eq_abs]
        refine (norm_tsum_le_tsum_norm ?_).trans ((((hXg n).sub hyg).norm).tsum_le_tsum
          (fun i => ?_) ((hdabs n).mul_left B))
        · exact ((hXg n).sub hyg).norm
        · rw [Real.norm_eq_abs, ← sub_mul, abs_mul, mul_comm]
          exact mul_le_mul_of_nonneg_right (hg i) (abs_nonneg _)
    _ = B * ∑' i, |X n i - y i| := tsum_mul_left

/-- **Long-genome limit of the deterministic Moran trajectories of the quasispecies model.**
Let `κ ≥ 2`, `a ≥ 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Let
`ℓₙ → ∞` and `qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. For every `n` let `xₙ : ℕ → ℝ^{ℓₙ+1}`
satisfy `xₙ,ₖ(m + 1) = ∑ᵢ xₙ,ᵢ(m) f(i) M(i, k) / ∑ᵢ xₙ,ᵢ(m) f(i)` for all `m` and `k`, where `M`
is the class mutation matrix with parameters `κ`, `ℓₙ`, `qₙ`, with `xₙ(0)` having nonnegative
entries summing to one; write `xₙ,ₖ(m) = 0` for `k > ℓₙ`. Let `y : ℕ → ℕ → ℝ` satisfy
`yₖ(m + 1) = ∑_{i=0}^{k} yᵢ(m) f(i) e^{-a} a^{k-i} / (k-i)! / ∑_{i ≥ 0} yᵢ(m) f(i)` for all `m`
and `k`, with `y(0)` having nonnegative entries summing to one. If `xₙ,ₖ(0) → yₖ(0)` for every
`k`, then `xₙ,ₖ(m) → yₖ(m)` for every `m` and `k`.

Dalmau (2017) states this, by analogy with Theorem 3.2, for `a > 0` and fitnesses satisfying
Assumption (B), `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Section 2 (the models (DM) and (DM∞)) and the sentence after Theorem 3.3. -/
theorem tendsto_moran_trajectory (hκ : 2 ≤ κ) (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : ∀ n, 0 < q n ∧ q n < 1)
    (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) {x : ∀ n, ℕ → Fin (ℓ n + 1) → ℝ}
    (hx : ∀ n m k, x n (m + 1) k =
      (∑ i, x n m i * f i * mutationMatrix κ (ℓ n) (q n) i k) / ∑ i, x n m i * f i)
    (hx0 : ∀ n i, 0 ≤ x n 0 i) (hx1 : ∀ n, ∑ i, x n 0 i = 1) {y : ℕ → ℕ → ℝ}
    (hy : ∀ m k, y (m + 1) k = (∑ i ∈ Finset.range (k + 1), y m i * f i *
      (Real.exp (-a) * a ^ (k - i) / (k - i).factorial)) / ∑' i, y m i * f i)
    (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : HasSum (y 0) 1)
    (hinit : ∀ k, Tendsto (fun n => if h : k < ℓ n + 1 then x n 0 ⟨k, h⟩ else 0) atTop
      (𝓝 (y 0 k))) (m k : ℕ) :
    Tendsto (fun n => if h : k < ℓ n + 1 then x n m ⟨k, h⟩ else 0) atTop (𝓝 (y m k)) := by
  classical
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hq' : ∀ n, 0 ≤ q n ∧ q n ≤ 1 := fun n => ⟨(hq n).1.le, (hq n).2.le⟩
  have hM0 : ∀ n (i k : Fin (ℓ n + 1)), 0 ≤ mutationMatrix κ (ℓ n) (q n) i k := fun n i k =>
    mutationWeight_nonneg hκ (hq n).1.le (hq n).2.le i k
  -- the finite iterates stay in the simplex
  have hxs : ∀ n m, (∀ i, 0 ≤ x n m i) ∧ ∑ i, x n m i = 1 := by
    intro n m
    induction m with
    | zero => exact ⟨hx0 n, hx1 n⟩
    | succ m ih =>
      obtain ⟨h0, h1⟩ := ih
      have hpos : 0 < ∑ i, x n m i * f i := by
        obtain ⟨i, hi⟩ : ∃ i, x n m i ≠ 0 := by
          by_contra h
          push Not at h
          simp [h] at h1
        exact Finset.sum_pos' (fun j _ => mul_nonneg (h0 j) (hf0 j).le)
          ⟨i, Finset.mem_univ _, mul_pos (lt_of_le_of_ne (h0 i) (Ne.symm hi)) (hf0 i)⟩
      refine ⟨fun k => ?_, ?_⟩
      · rw [hx n m k]
        exact div_nonneg (Finset.sum_nonneg fun i _ =>
          mul_nonneg (mul_nonneg (h0 i) (hf0 i).le) (hM0 n i k)) hpos.le
      · simp only [hx n m, ← Finset.sum_div]
        rw [div_eq_one_iff_eq hpos.ne', Finset.sum_comm]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← Finset.mul_sum, sum_mutationMatrix, mul_one]
  -- the infinite iterates stay probability vectors
  have hys : ∀ m, (∀ k, 0 ≤ y m k) ∧ HasSum (y m) 1 := by
    intro m
    induction m with
    | zero => exact ⟨hy0, hy1⟩
    | succ m ih =>
      obtain ⟨h0, h1⟩ := ih
      have hyf := summable_norm_mul_of_abs_le h1.summable h0 hB
      have hpos : 0 < ∑' i, y m i * f i := by
        obtain ⟨i, hi⟩ : ∃ i, y m i ≠ 0 := by
          by_contra h
          push Not at h
          have : HasSum (y m) 0 := by
            rw [show y m = 0 from funext h]
            exact hasSum_zero
          exact one_ne_zero (h1.unique this)
        exact hyf.of_norm.tsum_pos (fun j => mul_nonneg (h0 j) (hf0 j).le) i
          (mul_pos (lt_of_le_of_ne (h0 i) (Ne.symm hi)) (hf0 i))
      refine ⟨fun k => ?_, ?_⟩
      · rw [hy m k]
        exact div_nonneg (Finset.sum_nonneg fun i _ => mul_nonneg (mul_nonneg (h0 i)
          (hf0 i).le) (by positivity)) hpos.le
      · have h2 := (hasSum_conv_poisson ha hyf).div_const (∑' i, y m i * f i)
        rw [div_self hpos.ne'] at h2
        refine h2.congr_fun fun k => ?_
        rw [hy m k]
  -- induction on the generation
  induction m generalizing k with
  | zero => exact hinit k
  | succ m ih =>
    set X : ℕ → ℕ → ℝ := fun n k => if h : k < ℓ n + 1 then x n m ⟨k, h⟩ else 0 with hX
    have hX0 : ∀ n i, 0 ≤ X n i := fun n i => by
      simp only [hX]
      split_ifs
      · exact (hxs n m).1 _
      · exact le_rfl
    have hfin : ∀ n (g : ℕ → ℝ), ∑ i, x n m i * g i =
        ∑ i ∈ Finset.range (ℓ n + 1), X n i * g i := by
      intro n g
      rw [← Fin.sum_univ_eq_sum_range (fun i => X n i * g i)]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [hX, dite_eq_left i.isLt, Fin.eta]
    have hX1 : ∀ n, ∑ i ∈ Finset.range (ℓ n + 1), X n i = 1 := fun n => by
      have := hfin n (fun _ => 1)
      simp only [mul_one] at this
      rw [← this, (hxs n m).2]
    have hnum := tendsto_sum_mutationWeight hκ ha hB hq' hℓ hq0 hℓq hX0 (fun n => (hX1 n).le)
      ih k
    have hXs : ∀ n, HasSum (X n) 1 := fun n => by
      rw [← hX1 n]
      refine hasSum_sum_of_ne_finset_zero fun i hi => ?_
      have : ¬ i < ℓ n + 1 := fun h => hi (Finset.mem_range.2 h)
      simp only [hX, dite_eq_right this]
    have hden : Tendsto (fun n => ∑ i ∈ Finset.range (ℓ n + 1), X n i * f i) atTop
        (𝓝 (∑' i, y m i * f i)) := by
      refine (tendsto_tsum_mul_of_tendsto hB hX0 hXs (hys m).1 (hys m).2 ih).congr fun n => ?_
      refine tsum_eq_sum fun i hi => ?_
      have : ¬ i < ℓ n + 1 := fun h => hi (Finset.mem_range.2 h)
      simp only [hX, dite_eq_right this, zero_mul]
    have hpos : ∑' i, y m i * f i ≠ 0 := by
      have hyf := summable_norm_mul_of_abs_le (hys m).2.summable (hys m).1 hB
      obtain ⟨i, hi⟩ : ∃ i, y m i ≠ 0 := by
        by_contra h
        push Not at h
        have : HasSum (y m) 0 := by
          rw [show y m = 0 from funext h]
          exact hasSum_zero
        exact one_ne_zero ((hys m).2.unique this)
      exact (hyf.of_norm.tsum_pos (fun j => mul_nonneg ((hys m).1 j) (hf0 j).le) i
        (mul_pos (lt_of_le_of_ne ((hys m).1 i) (Ne.symm hi)) (hf0 i))).ne'
    have hlimit := hnum.div hden hpos
    rw [hy m k]
    refine hlimit.congr' ?_
    filter_upwards [hℓ.eventually_ge_atTop k] with n hn
    have hk : k < ℓ n + 1 := by omega
    rw [Pi.div_apply, dite_eq_left hk, hx n m ⟨k, hk⟩, hfin n f]
    simp only [mutationMatrix_eq_weight]
    congr 1
    rw [← hfin n (fun i => f i * mutationWeight κ (ℓ n) (q n) i k)]
    exact Finset.sum_congr rfl fun i _ => by ring

/-! ### Convergence of the trajectories of Eigen's model -/

-- For `κ ≥ 2`, `0 ≤ q ≤ 1` and `f ≥ 0`, solutions of Eigen's finite system started in the
-- simplex stay in it.
private theorem eigen_mem_simplex (hκ : 2 ≤ κ) (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    {f : Fin (ℓ + 1) → ℝ} (hf : ∀ i, 0 ≤ f i) {x : ℝ → Fin (ℓ + 1) → ℝ}
    (hx : ∀ t, 0 ≤ t →
      HasDerivAt x (replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q) (x t)) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx1 : ∑ i, x 0 i = 1) {t : ℝ} (ht : 0 ≤ t) :
    (∀ i, 0 ≤ x t i) ∧ ∑ i, x t i = 1 := by
  have hM1 := sum_mutationMatrix κ ℓ q
  refine ⟨fun i => ?_, MetaMathlibExt.Matrix.sum_eq_one_of_hasDerivAt_vecMul_sub
    (W := Matrix.diagonal f * mutationMatrix κ ℓ q)
    (fun s hs => by rw [← replicatorMutatorField_eq_vecMul_sub hM1]; exact hx s hs) hx1 ht⟩
  have hF : LocallyLipschitz (replicatorMutatorField (fun _ => f) (mutationMatrix κ ℓ q)) := by
    refine ContDiff.locallyLipschitz (𝕂 := ℝ) ?_
    unfold replicatorMutatorField meanFitness
    refine contDiff_pi.2 fun k => ?_
    fun_prop
  refine MetaMathlibExt.orthant_invariant_of_boundary_nonneg hF (fun y hy k hk => ?_)
    (convex_Ici 0) (fun s hs => hx s hs) (Set.mem_Ici.2 le_rfl) hx0 t ht ht i
  simp only [replicatorMutatorField, meanFitness, hk, zero_mul, sub_zero]
  exact Finset.sum_nonneg fun j _ => mul_nonneg (mul_nonneg (hy j) (hf j))
    (mutationWeight_nonneg hκ hq0 hq1 j k)

-- The coordinates of a solution of the infinite system solve the coordinate equations at every
-- `t ≥ 0`.
private theorem hasDerivAt_coord {y : ℝ → ℓ¹(ℕ, ℝ)} (hy : IsInfiniteSolution f a y) (k : ℕ)
    {s : ℝ} (hs : 0 ≤ s) : HasDerivAt (fun s => y s k) (infiniteField f a (y s) k) s := by
  obtain ⟨v, hv, hvf⟩ := hy s hs
  have h := (lp.evalCLM ℝ (fun _ : ℕ => ℝ) 1 k).hasFDerivAt.comp_hasDerivAt s hv
  rw [← congrFun hvf k]
  exact h

-- The field estimate at a fixed time: let `a ≥ 0`, `f ≥ 0`, `|f| ≤ B`, `|f(i) - 1| ≤ η` for
-- `i > N`, `N ≤ ℓ`, `M ≥ 0` and `δ ≥ 0` with `M(i, j) ≤ δ` for `j ≤ N` and `j < i ≤ ℓ`; let
-- `X ≥ 0` with `∑_{i ≤ ℓ} Xᵢ = 1` and `y ≥ 0` with `∑ yᵢ = 1`. Then the first `N + 1`
-- coordinates of the difference of Eigen's field (with the matrix `M`) and the infinite field are
-- bounded by `(3B + 1)` times those of `X - y`, plus the entry errors of `M`, `δ` and `η`.
private theorem sum_abs_field_sub_le (ha : 0 ≤ a) (hf0 : ∀ k, 0 ≤ f k) {B : ℝ}
    (hB : ∀ k, |f k| ≤ B) {N : ℕ} {η : ℝ} (hη : ∀ i, N < i → |f i - 1| ≤ η)
    {ℓ : ℕ} (hNℓ : N ≤ ℓ) {M : ℕ → ℕ → ℝ} (hM0 : ∀ i j, 0 ≤ M i j) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hδ : ∀ j ≤ N, ∀ i, j < i → i ≤ ℓ → M i j ≤ δ)
    {X : ℕ → ℝ} (hX0 : ∀ i, 0 ≤ X i) (hX1 : ∑ i ∈ Finset.range (ℓ + 1), X i = 1)
    {y : ℕ → ℝ} (hy0 : ∀ i, 0 ≤ y i) (hy1 : HasSum y 1) :
    ∑ j ∈ Finset.range (N + 1),
      |(∑ i ∈ Finset.range (ℓ + 1), X i * f i * M i j -
          X j * ∑ i ∈ Finset.range (ℓ + 1), X i * f i) - infiniteField f a y j| ≤
      (3 * B + 1) * ∑ j ∈ Finset.range (N + 1), |X j - y j| +
        (B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
          |M i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial| +
          B * (N + 1) * δ + 2 * η) := by
  set P : ℕ → ℝ := fun m => Real.exp (-a) * a ^ m / m.factorial with hP
  have hP0 : ∀ m, 0 ≤ P m := fun m => by positivity
  have hPsum : ∀ K, ∑ m ∈ Finset.range K, P m ≤ 1 := fun K => by
    have h := Real.sum_le_exp_of_nonneg ha K
    simp only [hP, mul_div_assoc, ← Finset.mul_sum]
    calc Real.exp (-a) * ∑ m ∈ Finset.range K, a ^ m / m.factorial
        ≤ Real.exp (-a) * Real.exp a := mul_le_mul_of_nonneg_left h (Real.exp_pos _).le
      _ = 1 := by rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hfB : ∀ i, f i ≤ B := fun i => (le_abs_self _).trans (hB i)
  have hf1 : ∀ i, |f i - 1| ≤ B + 1 := fun i => by
    calc |f i - 1| ≤ |f i| + |(1 : ℝ)| := abs_sub _ _
      _ ≤ B + 1 := by rw [abs_one]; linarith [hB i]
  have hXle : ∀ i ∈ Finset.range (ℓ + 1), X i ≤ 1 := fun i hi =>
    hX1 ▸ Finset.single_le_sum (fun j _ => hX0 j) hi
  set S := ∑ j ∈ Finset.range (N + 1), |X j - y j| with hS
  set φX := ∑ i ∈ Finset.range (ℓ + 1), X i * f i with hφX
  set φy := ∑' i, y i * f i with hφy
  have hyf : Summable fun i => y i * f i :=
    (summable_norm_mul_of_abs_le hy1.summable hy0 hB).of_norm
  have hφX0 : 0 ≤ φX := Finset.sum_nonneg fun i _ => mul_nonneg (hX0 i) (hf0 i)
  have hφXB : φX ≤ B := by
    calc φX ≤ ∑ i ∈ Finset.range (ℓ + 1), X i * B :=
          Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hfB i) (hX0 i)
      _ = B := by rw [← Finset.sum_mul, hX1, one_mul]
  -- the mean fitnesses differ by at most `(B + 1) S + 2η`
  have hφ : |φX - φy| ≤ (B + 1) * S + 2 * η := by
    have hη0 : 0 ≤ η := (abs_nonneg _).trans (hη (N + 1) (Nat.lt_succ_self N))
    have hyf1 : Summable fun i => y i * (f i - 1) :=
      Summable.of_norm <| ((summable_norm_mul_of_abs_le hy1.summable hy0 hf1).congr fun i => rfl)
    have h1 : φX - φy = ∑ i ∈ Finset.range (ℓ + 1), X i * (f i - 1) -
        ∑' i, y i * (f i - 1) := by
      have e1 : ∑ i ∈ Finset.range (ℓ + 1), X i * (f i - 1) = φX - 1 := by
        simp only [mul_sub, mul_one, Finset.sum_sub_distrib, hX1, hφX]
      have e2 : ∑' i, y i * (f i - 1) = φy - 1 := by
        simp only [mul_sub, mul_one]
        rw [hyf.tsum_sub hy1.summable, hy1.tsum_eq]
      rw [e1, e2]
      ring
    rw [h1, ← Finset.sum_range_add_sum_Ico _ (by omega : N + 1 ≤ ℓ + 1),
      ← hyf1.sum_add_tsum_nat_add (N + 1)]
    have hT1 : |∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * (f i - 1)| ≤ η := by
      calc |∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * (f i - 1)|
          ≤ ∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * η :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => by
              rw [abs_mul, abs_of_nonneg (hX0 i)]
              exact mul_le_mul_of_nonneg_left (hη i (by
                have := (Finset.mem_Ico.1 hi).1; omega)) (hX0 i))
        _ = (∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i) * η := by rw [Finset.sum_mul]
        _ ≤ 1 * η := by
            refine mul_le_mul_of_nonneg_right ?_ hη0
            rw [← hX1]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ => hX0 i
        _ = η := one_mul η
    have hT2 : |∑' j, y (j + (N + 1)) * (f (j + (N + 1)) - 1)| ≤ η := by
      have hs : Summable fun j => y (j + (N + 1)) :=
        (summable_nat_add_iff (N + 1)).2 hy1.summable
      have hs' : Summable fun j => ‖y (j + (N + 1)) * (f (j + (N + 1)) - 1)‖ :=
        ((summable_nat_add_iff (N + 1)).2
          (summable_norm_mul_of_abs_le hy1.summable hy0 hf1))
      rw [← Real.norm_eq_abs]
      refine (norm_tsum_le_tsum_norm hs').trans ?_
      calc ∑' j, ‖y (j + (N + 1)) * (f (j + (N + 1)) - 1)‖ ≤ ∑' j, η * y (j + (N + 1)) :=
            hs'.tsum_le_tsum (fun j => by
              rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (hy0 _), Real.norm_eq_abs,
                mul_comm]
              exact mul_le_mul_of_nonneg_right (hη _ (by omega)) (hy0 _)) (hs.mul_left η)
        _ = η * ∑' j, y (j + (N + 1)) := tsum_mul_left
        _ ≤ η * 1 := by
            refine mul_le_mul_of_nonneg_left ?_ hη0
            have := hy1.summable.sum_add_tsum_nat_add (N + 1)
            rw [hy1.tsum_eq] at this
            have h0 : 0 ≤ ∑ i ∈ Finset.range (N + 1), y i := Finset.sum_nonneg fun i _ => hy0 i
            linarith
        _ = η := mul_one η
    have hT3 : |∑ i ∈ Finset.range (N + 1), X i * (f i - 1) -
        ∑ i ∈ Finset.range (N + 1), y i * (f i - 1)| ≤ (B + 1) * S := by
      rw [← Finset.sum_sub_distrib, hS, Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [← sub_mul, abs_mul, mul_comm]
      exact mul_le_mul_of_nonneg_right (hf1 i) (abs_nonneg _)
    calc |∑ i ∈ Finset.range (N + 1), X i * (f i - 1) +
          ∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * (f i - 1) -
          (∑ i ∈ Finset.range (N + 1), y i * (f i - 1) +
            ∑' j, y (j + (N + 1)) * (f (j + (N + 1)) - 1))|
        ≤ |∑ i ∈ Finset.range (N + 1), X i * (f i - 1) -
            ∑ i ∈ Finset.range (N + 1), y i * (f i - 1)| +
          |∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * (f i - 1)| +
          |∑' j, y (j + (N + 1)) * (f (j + (N + 1)) - 1)| := by
          have := abs_add_three (∑ i ∈ Finset.range (N + 1), X i * (f i - 1) -
            ∑ i ∈ Finset.range (N + 1), y i * (f i - 1))
            (∑ i ∈ Finset.Ico (N + 1) (ℓ + 1), X i * (f i - 1))
            (-∑' j, y (j + (N + 1)) * (f (j + (N + 1)) - 1))
          rw [abs_neg] at this
          convert this using 2
          ring
      _ ≤ (B + 1) * S + η + η := by linarith
      _ = (B + 1) * S + 2 * η := by ring
  -- the coordinatewise bound
  have hj : ∀ j ∈ Finset.range (N + 1),
      |(∑ i ∈ Finset.range (ℓ + 1), X i * f i * M i j - X j * φX) - infiniteField f a y j| ≤
        B * ∑ i ∈ Finset.range (j + 1), |X i - y i| * P (j - i) +
        B * ∑ i ∈ Finset.range (j + 1), |M i j - P (j - i)| + B * δ + B * |X j - y j| +
        y j * |φX - φy| := by
    intro j hj
    have hjN : j ≤ N := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
    have hsplit := Finset.sum_range_add_sum_Ico (fun i => X i * f i * M i j)
      (by omega : j + 1 ≤ ℓ + 1)
    have hIF : infiniteField f a y j =
        ∑ i ∈ Finset.range (j + 1), y i * f i * P (j - i) - y j * φy := rfl
    have hdecomp : (∑ i ∈ Finset.range (ℓ + 1), X i * f i * M i j - X j * φX) -
        infiniteField f a y j =
        ∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i) +
          ∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i)) +
          ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j -
          (X j - y j) * φX - y j * (φX - φy) := by
      rw [hIF, ← hsplit]
      simp only [sub_mul, mul_sub, Finset.sum_sub_distrib]
      ring
    rw [hdecomp]
    have hA : |∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i)| ≤
        B * ∑ i ∈ Finset.range (j + 1), |X i - y i| * P (j - i) := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
      rw [abs_mul, abs_mul, abs_of_nonneg (hP0 _)]
      have := mul_le_mul_of_nonneg_left (hB i) (abs_nonneg (X i - y i))
      nlinarith [hP0 (j - i), abs_nonneg (X i - y i)]
    have hC : |∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i))| ≤
        B * ∑ i ∈ Finset.range (j + 1), |M i j - P (j - i)| := by
      rw [Finset.mul_sum]
      refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i hi => ?_)
      have hXi : X i ≤ 1 := hXle i (Finset.mem_range.2 (by
        have := Finset.mem_range.1 hi; omega))
      rw [abs_mul, abs_mul, abs_of_nonneg (hX0 i)]
      have h1 : X i * |f i| ≤ B := by
        calc X i * |f i| ≤ 1 * B := mul_le_mul hXi (hB i) (abs_nonneg _) zero_le_one
          _ = B := one_mul B
      exact mul_le_mul_of_nonneg_right h1 (abs_nonneg _)
    have hR : |∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j| ≤ B * δ := by
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ =>
        mul_nonneg (mul_nonneg (hX0 i) (hf0 i)) (hM0 i j))]
      calc ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j
          ≤ ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * (B * δ) :=
            Finset.sum_le_sum fun i hi => by
              have hi' := Finset.mem_Ico.1 hi
              rw [mul_assoc]
              exact mul_le_mul_of_nonneg_left (mul_le_mul (hfB i)
                (hδ j hjN i (by omega) (by omega)) (hM0 i j) hB0) (hX0 i)
        _ = (∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i) * (B * δ) := by rw [Finset.sum_mul]
        _ ≤ 1 * (B * δ) := by
            refine mul_le_mul_of_nonneg_right ?_ (mul_nonneg hB0 hδ0)
            rw [← hX1]
            exact Finset.sum_le_sum_of_subset_of_nonneg
              (fun i hi => Finset.mem_range.2 (Finset.mem_Ico.1 hi).2) fun i _ _ => hX0 i
        _ = B * δ := one_mul _
    have hD : |(X j - y j) * φX| ≤ B * |X j - y j| := by
      rw [abs_mul, abs_of_nonneg hφX0, mul_comm]
      exact mul_le_mul_of_nonneg_right hφXB (abs_nonneg _)
    have hE : |y j * (φX - φy)| = y j * |φX - φy| := by
      rw [abs_mul, abs_of_nonneg (hy0 j)]
    calc |∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i) +
          ∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i)) +
          ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j -
          (X j - y j) * φX - y j * (φX - φy)|
        ≤ |∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i)| +
          |∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i))| +
          |∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j| +
          |(X j - y j) * φX| + |y j * (φX - φy)| := by
          have h1 := abs_sub (∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i) +
            ∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i)) +
            ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j - (X j - y j) * φX)
            (y j * (φX - φy))
          have h2 := abs_sub (∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i) +
            ∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i)) +
            ∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j) ((X j - y j) * φX)
          have h3 := abs_add_three (∑ i ∈ Finset.range (j + 1), (X i - y i) * f i * P (j - i))
            (∑ i ∈ Finset.range (j + 1), X i * f i * (M i j - P (j - i)))
            (∑ i ∈ Finset.Ico (j + 1) (ℓ + 1), X i * f i * M i j)
          linarith
      _ ≤ _ := by rw [hE]; linarith
  -- sum over `j ≤ N`
  have hswap : ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), |X i - y i| * P (j - i)
      ≤ S := by
    rw [Finset.sum_range_diag_flip (N + 1) (fun i m => |X i - y i| * P m), hS]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [← Finset.mul_sum]
    calc |X i - y i| * ∑ m ∈ Finset.range (N + 1 - i), P m ≤ |X i - y i| * 1 :=
          mul_le_mul_of_nonneg_left (hPsum _) (abs_nonneg _)
      _ = |X i - y i| := mul_one _
  have hysum : ∑ j ∈ Finset.range (N + 1), y j ≤ 1 :=
    sum_le_hasSum _ (fun i _ => hy0 i) hy1
  calc ∑ j ∈ Finset.range (N + 1),
        |(∑ i ∈ Finset.range (ℓ + 1), X i * f i * M i j - X j * φX) - infiniteField f a y j|
      ≤ ∑ j ∈ Finset.range (N + 1),
          (B * ∑ i ∈ Finset.range (j + 1), |X i - y i| * P (j - i) +
            B * ∑ i ∈ Finset.range (j + 1), |M i j - P (j - i)| + B * δ + B * |X j - y j| +
            y j * |φX - φy|) := Finset.sum_le_sum hj
    _ = B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), |X i - y i| * P (j - i) +
          B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), |M i j - P (j - i)| +
          (N + 1) * (B * δ) + B * S + (∑ j ∈ Finset.range (N + 1), y j) * |φX - φy| := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.sum_mul,
          Finset.sum_const, Finset.card_range, nsmul_eq_mul, hS]
        push_cast
        ring
    _ ≤ B * S + B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1), |M i j - P (j - i)| +
          (N + 1) * (B * δ) + B * S + 1 * ((B + 1) * S + 2 * η) := by
        have h1 := mul_le_mul_of_nonneg_left hswap hB0
        have h2 : (∑ j ∈ Finset.range (N + 1), y j) * |φX - φy| ≤ 1 * ((B + 1) * S + 2 * η) :=
          mul_le_mul hysum hφ (abs_nonneg _) zero_le_one
        linarith
    _ = _ := by simp only [hP]; ring

-- Grönwall comparison, in the `ℓ¹` norm on the first `N + 1` classes, of a solution of Eigen's
-- system started in the simplex with a solution of the infinite system started in `E`, for
-- `κ ≥ 2`, `a ≥ 0`, `f` positive with `f(k) → 1`, `|f| ≤ B`, `|f(i) - 1| ≤ η` for `i > N`,
-- `0 ≤ q ≤ 1`, `N ≤ ℓ` and back-mutation weights at most `δ ≥ 0` into the first `N + 1` classes.
private theorem trajectory_bound (hκ : 2 ≤ κ) (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {B : ℝ} (hB : ∀ k, |f k| ≤ B) {N : ℕ} {η : ℝ}
    (hη : ∀ i, N < i → |f i - 1| ≤ η) (hq0 : 0 ≤ q) (hq1 : q ≤ 1) (hNℓ : N ≤ ℓ) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ j ≤ N, ∀ i, j < i → i ≤ ℓ → mutationWeight κ ℓ q i j ≤ δ)
    {x : ℝ → Fin (ℓ + 1) → ℝ}
    (hx : ∀ t, 0 ≤ t →
      HasDerivAt x
        (replicatorMutatorField (fun _ (i : Fin _) => f i) (mutationMatrix κ ℓ q) (x t)) t)
    (hx0 : ∀ i, 0 ≤ x 0 i) (hx1 : ∑ i, x 0 i = 1) {y : ℝ → ℓ¹(ℕ, ℝ)}
    (hy : IsInfiniteSolution f a y) (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : ∑' k, y 0 k = 1) (T : ℝ) :
    ∀ t ∈ Set.Icc 0 T, ∑ j ∈ Finset.range (N + 1),
      |(if h : j < ℓ + 1 then x t ⟨j, h⟩ else 0) - y t j| ≤
      gronwallBound (∑ j ∈ Finset.range (N + 1),
        |(if h : j < ℓ + 1 then x 0 ⟨j, h⟩ else 0) - y 0 j|) (3 * B + 1)
        (B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
          |mutationWeight κ ℓ q i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial| +
          B * (N + 1) * δ + 2 * η) t := by
  classical
  set X : ℝ → ℕ → ℝ := fun t j => if h : j < ℓ + 1 then x t ⟨j, h⟩ else 0 with hX
  set e := (PiLp.continuousLinearEquiv 1 ℝ (fun _ : Fin (N + 1) => ℝ)).symm with he
  set D : ℝ → PiLp 1 (fun _ : Fin (N + 1) => ℝ) :=
    fun t => e (fun j => X t j - y t j) with hD
  set EF : ℝ → ℕ → ℝ := fun t j => ∑ i ∈ Finset.range (ℓ + 1),
    X t i * f i * mutationWeight κ ℓ q i j - X t j * ∑ i ∈ Finset.range (ℓ + 1), X t i * f i
    with hEF
  set D' : ℝ → PiLp 1 (fun _ : Fin (N + 1) => ℝ) :=
    fun t => e (fun j => EF t j - infiniteField f a (y t) j) with hD'
  have hjℓ : ∀ j : Fin (N + 1), (j : ℕ) < ℓ + 1 := fun j => by have := j.isLt; omega
  -- sums over the classes as sums over `range`
  have hfin : ∀ t (g : ℕ → ℝ), ∑ i, x t i * g i = ∑ i ∈ Finset.range (ℓ + 1), X t i * g i := by
    intro t g
    rw [← Fin.sum_univ_eq_sum_range (fun i => X t i * g i)]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [hX, dite_eq_left i.isLt, Fin.eta]
  -- the derivative
  have hderiv : ∀ t, 0 ≤ t → HasDerivAt D (D' t) t := by
    intro t ht
    refine e.hasFDerivAt.comp_hasDerivAt t (hasDerivAt_pi.2 fun j => ?_)
    have h1 := hasDerivAt_pi.1 (hx t ht) ⟨j, hjℓ j⟩
    have h2 := hasDerivAt_coord hy j ht
    have hXj : (fun s => X s j) = fun s => x s ⟨j, hjℓ j⟩ := by
      funext s
      simp only [hX, dite_eq_left (hjℓ j)]
    have hXjt : X t j = x t ⟨j, hjℓ j⟩ := by simp only [hX, dite_eq_left (hjℓ j)]
    have hEFj : EF t j = replicatorMutatorField (fun _ (i : Fin _) => f i)
        (mutationMatrix κ ℓ q) (x t) ⟨j, hjℓ j⟩ := by
      have h3 : ∑ i : Fin (ℓ + 1), x t i * f i * mutationWeight κ ℓ q i j =
          ∑ i ∈ Finset.range (ℓ + 1), X t i * f i * mutationWeight κ ℓ q i j := by
        simp only [mul_assoc]
        exact hfin t (fun i => f i * mutationWeight κ ℓ q i j)
      simp only [hEF, replicatorMutatorField, meanFitness, mutationMatrix_eq_weight, h3, hfin t f,
        hXjt]
    have h3 : HasDerivAt (fun s => X s j)
        (replicatorMutatorField (fun _ (i : Fin _) => f i) (mutationMatrix κ ℓ q) (x t)
          ⟨j, hjℓ j⟩) t := by
      rw [hXj]
      exact h1
    change HasDerivAt (fun s => X s j - y s j) (EF t j - infiniteField f a (y t) j) t
    rw [hEFj]
    exact h3.sub h2
  have hnormD : ∀ t, ‖D t‖ = ∑ j ∈ Finset.range (N + 1), |X t j - y t j| := by
    intro t
    rw [PiLp.norm_eq_of_L1]
    simp only [hD, he, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply, Real.norm_eq_abs]
    exact Fin.sum_univ_eq_sum_range (fun j => |X t j - y t j|) (N + 1)
  have hnormD' : ∀ t, ‖D' t‖ = ∑ j ∈ Finset.range (N + 1),
      |EF t j - infiniteField f a (y t) j| := by
    intro t
    rw [PiLp.norm_eq_of_L1]
    simp only [hD', he, PiLp.coe_symm_continuousLinearEquiv, PiLp.toLp_apply,
      Real.norm_eq_abs]
    exact Fin.sum_univ_eq_sum_range (fun j => |EF t j - infiniteField f a (y t) j|) (N + 1)
  have hbound : ∀ t ∈ Set.Ico 0 T, ‖D' t‖ ≤ (3 * B + 1) * ‖D t‖ +
      (B * ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
        |mutationWeight κ ℓ q i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial| +
        B * (N + 1) * δ + 2 * η) := by
    intro t ht
    obtain ⟨hxt0, hxt1⟩ := eigen_mem_simplex hκ hq0 hq1 (fun i => (hf0 i).le) hx hx0 hx1 ht.1
    obtain ⟨hyt0, hyt1⟩ := isInfiniteSolution_mem_E ha hf0 hlim hy hy0 hy1 ht.1
    have hX0 : ∀ i, 0 ≤ X t i := fun i => by
      simp only [hX]
      split_ifs
      · exact hxt0 _
      · exact le_rfl
    have hX1 : ∑ i ∈ Finset.range (ℓ + 1), X t i = 1 := by
      have := hfin t (fun _ => 1)
      simp only [mul_one] at this
      rw [← this, hxt1]
    have hys : HasSum (fun k => y t k) 1 := by
      have := (summable_norm_lp (y t)).of_norm.hasSum
      rwa [hyt1] at this
    rw [hnormD', hnormD]
    exact sum_abs_field_sub_le ha (fun k => (hf0 k).le) hB hη hNℓ
      (fun i j => mutationWeight_nonneg hκ hq0 hq1 i j) hδ0 hδ hX0 hX1 hyt0 hys
  have hcont : ContinuousOn D (Set.Icc 0 T) := fun t ht =>
    (hderiv t ht.1).continuousAt.continuousWithinAt
  have key := norm_le_gronwallBound_of_norm_deriv_right_le hcont
    (fun t ht => (hderiv t ht.1).hasDerivWithinAt) le_rfl hbound
  intro t ht
  have h := key t ht
  rw [hnormD, hnormD 0, sub_zero] at h
  exact h

/-- **Long-genome limit of the trajectories of Eigen's quasispecies model.** Let `κ ≥ 2`,
`a ≥ 0`, and let `f : ℕ → ℝ` be positive fitnesses with `f(k) → 1`. Let `ℓₙ → ∞` and
`qₙ ∈ (0, 1)` with `qₙ → 0` and `ℓₙ qₙ → a`. For every `n` let `xₙ` solve Eigen's system for the
classes `{0, …, ℓₙ}`, the fitnesses `f(0), …, f(ℓₙ)` and the class mutation matrix with
parameters `κ`, `ℓₙ`, `qₙ`, on `t ≥ 0`, with `xₙ(0)` having nonnegative entries summing to one;
write `xₙ,ₖ = 0` for `k > ℓₙ`. Let `y` solve the infinite class system with `y(0)` having
nonnegative entries summing to one. If `xₙ,ₖ(0) → yₖ(0)` for every `k`, then for every `k` and
every `T`, `xₙ,ₖ(t) → yₖ(t)` uniformly for `t ∈ [0, T]`.

Dalmau (2017), Theorem 3.2, states this for `a > 0`, `T > 0` and fitnesses satisfying
Assumption (B), `f(0) > f(k) > 0` for `k ≥ 1` and `f(k) → 1`.

Source: J. Dalmau, *Asymptotic behavior of Eigen's quasispecies model*, arXiv:1704.07280v1
(2017), Theorem 3.2 and its proof in Section 5, corrected: there `δ` is chosen after constants
that grow with the number `n ≥ N(δ)` of classes compared; here the mean-fitness term is bounded
once using `∑ₖ yₖ(t) ≤ 1`, so that the Grönwall rate `3B + 1`, with `|f| ≤ B`, does not depend
on the number of classes compared. -/
theorem tendstoUniformlyOn_eigen_trajectory (hκ : 2 ≤ κ) (ha : 0 ≤ a) (hf0 : ∀ k, 0 < f k)
    (hlim : Tendsto f atTop (𝓝 1)) {ℓ : ℕ → ℕ} {q : ℕ → ℝ} (hq : ∀ n, 0 < q n ∧ q n < 1)
    (hℓ : Tendsto ℓ atTop atTop) (hq0 : Tendsto q atTop (𝓝 0))
    (hℓq : Tendsto (fun n => (ℓ n : ℝ) * q n) atTop (𝓝 a)) {x : ∀ n, ℝ → Fin (ℓ n + 1) → ℝ}
    (hx : ∀ n t, 0 ≤ t →
      HasDerivAt (x n) (replicatorMutatorField (fun _ (i : Fin _) => f i)
        (mutationMatrix κ (ℓ n) (q n)) (x n t)) t)
    (hx0 : ∀ n i, 0 ≤ x n 0 i) (hx1 : ∀ n, ∑ i, x n 0 i = 1) {y : ℝ → ℓ¹(ℕ, ℝ)}
    (hy : IsInfiniteSolution f a y) (hy0 : ∀ k, 0 ≤ y 0 k) (hy1 : ∑' k, y 0 k = 1)
    (hinit : ∀ k, Tendsto (fun n => if h : k < ℓ n + 1 then x n 0 ⟨k, h⟩ else 0) atTop
      (𝓝 (y 0 k))) (k : ℕ) (T : ℝ) :
    TendstoUniformlyOn (fun n t => if h : k < ℓ n + 1 then x n t ⟨k, h⟩ else 0)
      (fun t => y t k) atTop (Set.Icc 0 T) := by
  classical
  obtain ⟨B, hB⟩ := exists_abs_le_of_tendsto hlim
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  have hq' : ∀ n, 0 ≤ q n ∧ q n ≤ 1 := fun n => ⟨(hq n).1.le, (hq n).2.le⟩
  obtain ⟨A, hA⟩ := (Metric.isBounded_range_of_tendsto _ hℓq).exists_norm_le
  have hA' : ∀ n, (ℓ n : ℝ) * q n ≤ A := fun n =>
    le_trans (Real.le_norm_self _) (hA _ ⟨n, rfl⟩)
  set K : ℝ := 3 * B + 1 with hK_def
  have hK : 0 < K := by positivity
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  set G : ℝ := Real.exp (K * max T 0) with hG
  have hG1 : 1 ≤ G := Real.one_le_exp (by positivity)
  have hG0 : 0 < G := lt_of_lt_of_le one_pos hG1
  set η : ℝ := ε * K / (12 * G) with hη_def
  have hη0 : 0 < η := by positivity
  obtain ⟨N0, hN0⟩ := eventually_atTop.1 (hlim.eventually (Metric.closedBall_mem_nhds 1 hη0))
  set N : ℕ := max k N0 with hN
  have hη : ∀ i, N < i → |f i - 1| ≤ η := fun i hi => by
    have := hN0 i (by omega)
    rwa [Real.dist_eq] at this
  set c : ℝ := ε * K / (12 * G * (B + 1) * (N + 2)) with hc_def
  have hc0 : 0 < c := by positivity
  have hev2 : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
      |mutationWeight κ (ℓ n) (q n) i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial|
        ≤ c := by
    have hT : Tendsto (fun n => ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
        |mutationWeight κ (ℓ n) (q n) i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial|)
        atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range (N + 1)) fun j _ =>
        tendsto_finsetSum (Finset.range (j + 1)) fun i hi =>
          ((tendsto_mutationWeight (κ := κ) ha hq' hℓ hq0 hℓq
            (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))).sub_const
            (Real.exp (-a) * a ^ (j - i) / (j - i).factorial)).abs
      simpa using this
    exact hT.eventually (ge_mem_nhds hc0)
  have hev3 : ∀ᶠ n in atTop, ∀ j ≤ N, ∀ i, j < i → i ≤ ℓ n →
      mutationWeight κ (ℓ n) (q n) i j ≤ c := by
    have := (Finset.range (N + 1)).eventually_all.2 fun j _ =>
      eventually_mutationWeight_le hκ hq' hq0 hA' j hc0
    filter_upwards [this] with n hn j hj i hji hiℓ
    exact hn j (Finset.mem_range.2 (by omega)) i hji hiℓ
  have hev4 : ∀ᶠ n in atTop, ∑ j ∈ Finset.range (N + 1),
      |(if h : j < ℓ n + 1 then x n 0 ⟨j, h⟩ else 0) - y 0 j| ≤ c := by
    have hT : Tendsto (fun n => ∑ j ∈ Finset.range (N + 1),
        |(if h : j < ℓ n + 1 then x n 0 ⟨j, h⟩ else 0) - y 0 j|) atTop (𝓝 0) := by
      have := tendsto_finsetSum (Finset.range (N + 1)) fun j _ =>
        ((hinit j).sub_const (y 0 j)).abs
      simpa using this
    exact hT.eventually (ge_mem_nhds hc0)
  filter_upwards [hℓ.eventually_ge_atTop N, hev2, hev3, hev4] with n h1 h2 h3 h4 t ht
  have hb := trajectory_bound hκ ha hf0 hlim hB hη (hq n).1.le (hq n).2.le h1 hc0.le h3
    (hx n) (hx0 n) (hx1 n) hy hy0 hy1 T t ht
  have hkN : k < N + 1 := by omega
  have hk := Finset.single_le_sum (f := fun j =>
    |(if h : j < ℓ n + 1 then x n t ⟨j, h⟩ else 0) - y t j|) (fun j _ => abs_nonneg _)
    (Finset.mem_range.2 hkN)
  -- the Grönwall bound on `[0, T]`
  set δ0 := ∑ j ∈ Finset.range (N + 1),
    |(if h : j < ℓ n + 1 then x n 0 ⟨j, h⟩ else 0) - y 0 j| with hδ0
  set E1 := ∑ j ∈ Finset.range (N + 1), ∑ i ∈ Finset.range (j + 1),
    |mutationWeight κ (ℓ n) (q n) i j - Real.exp (-a) * a ^ (j - i) / (j - i).factorial|
    with hE1
  have hδ00 : 0 ≤ δ0 := Finset.sum_nonneg fun j _ => abs_nonneg _
  have hE10 : 0 ≤ E1 := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ => abs_nonneg _
  set ε' := B * E1 + B * (N + 1) * c + 2 * η with hε'
  have hε'0 : 0 ≤ ε' := by positivity
  have hexp : Real.exp (K * t) ≤ G := Real.exp_le_exp.2
    (mul_le_mul_of_nonneg_left (le_trans ht.2 (le_max_left T 0)) hK.le)
  have hgb : gronwallBound δ0 K ε' t ≤ G * δ0 + G * (ε' / K) := by
    rw [gronwallBound_of_K_ne_0 hK.ne']
    have h5 : Real.exp (K * t) - 1 ≤ G := by linarith [Real.exp_pos (K * t)]
    have h6 : 0 ≤ ε' / K := div_nonneg hε'0 hK.le
    nlinarith [mul_le_mul_of_nonneg_right hexp hδ00, mul_le_mul_of_nonneg_left h5 h6]
  have hε'le : ε' ≤ (B + 1) * (N + 2) * c + 2 * η := by
    have h7 : B * E1 ≤ (B + 1) * c := mul_le_mul (by linarith) h2 hE10 (by linarith)
    have h8 : B * (N + 1) * c ≤ (B + 1) * (N + 1) * c := by
      have : (0 : ℝ) ≤ (N + 1) * c := by positivity
      nlinarith
    rw [hε']
    nlinarith
  have hfinal : G * δ0 + G * (ε' / K) < ε := by
    have h9 : G * δ0 ≤ G * c := mul_le_mul_of_nonneg_left h4 hG0.le
    have h10 : G * (ε' / K) ≤ G * (((B + 1) * (N + 2) * c + 2 * η) / K) :=
      mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right hε'le hK.le) hG0.le
    have hGc : G * c = ε * K / (12 * (B + 1) * (N + 2)) := by
      rw [hc_def]
      field_simp
    have hGc' : G * c ≤ ε / 8 := by
      rw [hGc, div_le_div_iff₀ (by positivity) (by norm_num)]
      have hN0' : (0 : ℝ) ≤ N := Nat.cast_nonneg N
      rw [hK_def]
      nlinarith [mul_nonneg hε.le hB0, mul_nonneg (mul_nonneg hε.le hB0) hN0',
        mul_nonneg hε.le hN0']
    have hrest : G * (((B + 1) * (N + 2) * c + 2 * η) / K) = ε / 12 + ε / 6 := by
      rw [hc_def, hη_def]
      field_simp
      ring
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  exact lt_of_le_of_lt (hk.trans (hb.trans hgb)) hfinal

end Domains.Biology.Dynamics.QuasispeciesLongGenome
