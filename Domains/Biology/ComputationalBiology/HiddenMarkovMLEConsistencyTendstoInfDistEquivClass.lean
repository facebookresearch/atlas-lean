/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/
module

public import CSLibExt.MachineLearning.Sequence.HiddenMarkov
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
public import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli

/-!
# Consistency up to equivalence of maximum likelihood for finite hidden Markov models

For a regular finite hidden Markov family (nonempty compact parameter set `Θ ⊆ ℝ^p`, continuous
transition, emission and stationary initial weights, all transition and emission probabilities
positive), a true parameter `θ* ∈ Θ` and its stationary observation law `Q`, this module proves
`tendsto_infDist_equivClass` (Baum and Petrie 1966; Douc, Moulines and Rydén 2004, Theorem 1):
almost surely, the distance from any maximum likelihood estimate `θhat n` to the set of
parameters in `Θ` equivalent to `θ*` tends to `0`.

The proof bounds the Hellinger affinity `∑_y √(p̄_θ(y) p̄_θ*(y))` over observation words `y` of
length `n` for a parameter `θ` not equivalent to `θ*`. The words are cut into blocks of a length
`L` at which the two laws differ, separated by gaps of length `g`. Since the transition matrices
are positive, after `g` steps the hidden chain is within a factor `1 + ε` of its stationary law,
so the Cauchy–Schwarz inequality over the gap symbols bounds the affinity by `((1 + ε) a) ^ k`
for `k` blocks, where `a < 1` is the affinity of single blocks. The affinity therefore decays
exponentially, and the Markov inequality and the Borel–Cantelli lemma show that almost surely
`p̄_θ'(Y_0, …, Y_n) < p̄_θ*(Y_0, …, Y_n)` for all large `n`, uniformly for `θ'` near `θ`. A
compactness argument over the parameters at distance at least `ε` from the equivalence class
concludes.
-/

@[expose] public section

namespace WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted

open MeasureTheory Filter Topology
open Cslib.MachineLearning.Sequence.HiddenMarkov (HMM likelihood)

/-- **Finite hidden Markov model family.** On `r` hidden states and `K` symbols, over a parameter
set `Θ ⊆ ℝ^p`: transition weights `P θ`, emission weights `e θ` and initial weights `π θ`, which
may be any reals (all zero, for example). `HMMFamily.Regular` assumes that on `Θ` they are
positive transition and emission probabilities and a stationary initial probability vector,
continuous in `θ`. -/
structure HMMFamily (p r K : ℕ) where
  /-- The parameter set. -/
  Θ : Set (EuclideanSpace ℝ (Fin p))
  /-- Transition weights `P_θ(x, x')`; transition probabilities on `Θ` under `HMMFamily.Regular`. -/
  P : EuclideanSpace ℝ (Fin p) → Fin r → Fin r → ℝ
  /-- Emission weights `e_θ(x, y)`; emission probabilities on `Θ` under `HMMFamily.Regular`. -/
  e : EuclideanSpace ℝ (Fin p) → Fin r → Fin K → ℝ
  /-- Initial weights `π_θ(x)`; a stationary probability vector of `P_θ` on `Θ` under
  `HMMFamily.Regular`. -/
  π : EuclideanSpace ℝ (Fin p) → Fin r → ℝ

/-- The **standing assumptions**: `Θ` is nonempty and compact; on `Θ` the maps are continuous,
all transition and emission probabilities are positive, rows sum to `1`, and `π_θ` is a
stationary probability vector of `P_θ`. -/
structure HMMFamily.Regular {p r K : ℕ} (M : HMMFamily p r K) : Prop where
  /-- `Θ` is nonempty. -/
  nonempty : M.Θ.Nonempty
  /-- `Θ` is compact. -/
  compact : IsCompact M.Θ
  /-- `θ ↦ P_θ(x, x')` is continuous on `Θ`. -/
  contP : ∀ x x', ContinuousOn (fun θ => M.P θ x x') M.Θ
  /-- `θ ↦ e_θ(x, y)` is continuous on `Θ`. -/
  conte : ∀ x y, ContinuousOn (fun θ => M.e θ x y) M.Θ
  /-- `θ ↦ π_θ(x)` is continuous on `Θ`. -/
  contπ : ∀ x, ContinuousOn (fun θ => M.π θ x) M.Θ
  /-- Transition probabilities are positive on `Θ`. -/
  P_pos : ∀ θ ∈ M.Θ, ∀ x x', 0 < M.P θ x x'
  /-- Emission probabilities are positive on `Θ`. -/
  e_pos : ∀ θ ∈ M.Θ, ∀ x y, 0 < M.e θ x y
  /-- Transition rows sum to `1`. -/
  P_sum : ∀ θ ∈ M.Θ, ∀ x, ∑ x', M.P θ x x' = 1
  /-- Emission rows sum to `1`. -/
  e_sum : ∀ θ ∈ M.Θ, ∀ x, ∑ y, M.e θ x y = 1
  /-- `π_θ` is nonnegative. -/
  π_nonneg : ∀ θ ∈ M.Θ, ∀ x, 0 ≤ M.π θ x
  /-- `π_θ` has total mass `1`. -/
  π_sum : ∀ θ ∈ M.Θ, ∑ x, M.π θ x = 1
  /-- `π_θ` is stationary for `P_θ`. -/
  π_stationary : ∀ θ ∈ M.Θ, ∀ x', ∑ x, M.π θ x * M.P θ x x' = M.π θ x'

/-- The raw `HMM` structure built from the parameter weights `M.π θ`, `M.P θ`, and `M.e θ`. When
`M` is regular (`M.Regular`) and `θ ∈ M.Θ`, these weights are stochastic with stationary initial
law `M.π θ`, and `likelihood (M.toHMM θ) y n` is the stationary observation probability
`p̄_θ(y_0, …, y_n)`. -/
def HMMFamily.toHMM {p r K : ℕ} (M : HMMFamily p r K) (θ : EuclideanSpace ℝ (Fin p)) :
    HMM (Fin r) (Fin K) ℝ where
  init := M.π θ
  trans := M.P θ
  emit := M.e θ

/-- Cylinder-measure identity equating the real-valued cylinder measures
`Q.real {ω | ∀ i : Fin (n + 1), ω i = y i}` to `likelihood (M.toHMM θ) y n` for every `n` and
every sequence `y`. When `M` is regular (`M.Regular`), `θ ∈ M.Θ`, and `Q` is a probability
measure, this expresses that `Q` is the stationary observation law of `θ`. -/
def HMMFamily.IsObsLaw {p r K : ℕ} (M : HMMFamily p r K) (θ : EuclideanSpace ℝ (Fin p))
    (Q : Measure (ℕ → Fin K)) : Prop :=
  ∀ (n : ℕ) (y : ℕ → Fin K),
    Q.real {ω | ∀ i : Fin (n + 1), ω i = y i} = likelihood (M.toHMM θ) y n

/-- Raw likelihood equality: `likelihood (M.toHMM θ) y n = likelihood (M.toHMM θ') y n` for every
`n` and every observation sequence `y`. When `M` is regular (`M.Regular`) and `θ, θ' ∈ M.Θ`, this
expresses equality of the stationary observation laws of `θ` and `θ'`. -/
def HMMFamily.Equiv {p r K : ℕ} (M : HMMFamily p r K) (θ θ' : EuclideanSpace ℝ (Fin p)) :
    Prop :=
  ∀ (n : ℕ) (y : ℕ → Fin K), likelihood (M.toHMM θ) y n = likelihood (M.toHMM θ') y n

/-- **Log-likelihood.** `𝓛_n(θ) = log p̄_θ(Y_0, …, Y_n)` of the first `n + 1` observations, the
logarithm of `likelihood (M.toHMM θ) ω n`. `Real.log` sends `0` to `0` (not `-∞`) and `x < 0` to
`log |x|`; on `Θ` under `HMMFamily.Regular` the likelihood is positive. -/
noncomputable def HMMFamily.logLik {p r K : ℕ} (M : HMMFamily p r K)
    (θ : EuclideanSpace ℝ (Fin p)) (n : ℕ) (ω : ℕ → Fin K) : ℝ :=
  Real.log (likelihood (M.toHMM θ) ω n)

/-- **Maximum likelihood estimator.** Each `θhat n` depends only on the first `n + 1`
observations (two observation sequences that agree up to index `n` get the same estimate), is
measurable, takes values in `Θ`, and maximizes `𝓛_n` over `Θ`. -/
def HMMFamily.IsMLE {p r K : ℕ} (M : HMMFamily p r K)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) : Prop :=
  ∀ n, (∀ ω ω' : ℕ → Fin K, (∀ i ≤ n, ω i = ω' i) → θhat n ω = θhat n ω') ∧
    Measurable (θhat n) ∧ ∀ ω, θhat n ω ∈ M.Θ ∧
      ∀ θ ∈ M.Θ, M.logLik θ n ω ≤ M.logLik (θhat n ω) n ω

/-! ### Auxiliary results -/

section Aux

open Matrix

variable {r K : ℕ}

/-- The total mass `∑ s, v s` of a vector. -/
private def mass (v : Fin r → ℝ) : ℝ := ∑ s, v s

private theorem mass_nonneg {v : Fin r → ℝ} (hv : ∀ s, 0 ≤ v s) : 0 ≤ mass v :=
  Finset.sum_nonneg fun s _ => hv s

private theorem vecMul_nonneg {v : Fin r → ℝ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hv : ∀ s, 0 ≤ v s) (hA : ∀ i j, 0 ≤ A i j) (j : Fin r) : 0 ≤ (v ᵥ* A) j := by
  simp only [vecMul, dotProduct]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hv i) (hA i j)

private theorem matMul_nonneg {A B : Matrix (Fin r) (Fin r) ℝ} (hA : ∀ i j, 0 ≤ A i j)
    (hB : ∀ i j, 0 ≤ B i j) (i j : Fin r) : 0 ≤ (A * B) i j := by
  have h : (A * B) i j = ∑ k, A i k * B k j := Matrix.mul_apply
  rw [h]
  exact Finset.sum_nonneg fun k _ => mul_nonneg (hA i k) (hB k j)

private theorem one_nonneg' (i j : Fin r) : 0 ≤ (1 : Matrix (Fin r) (Fin r) ℝ) i j := by
  have h : (1 : Matrix (Fin r) (Fin r) ℝ) i j = if i = j then 1 else 0 := Matrix.one_apply
  rw [h]
  split_ifs <;> norm_num

private theorem mass_vecMul_le {u v : Fin r → ℝ} {A : Matrix (Fin r) (Fin r) ℝ}
    (hA : ∀ i j, 0 ≤ A i j) (huv : ∀ s, u s ≤ v s) : mass (u ᵥ* A) ≤ mass (v ᵥ* A) := by
  refine Finset.sum_le_sum fun j _ => ?_
  simp only [vecMul, dotProduct]
  exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (huv i) (hA i j)

private theorem mass_smul_vecMul (c : ℝ) (v : Fin r → ℝ) (A : Matrix (Fin r) (Fin r) ℝ) :
    mass ((c • v) ᵥ* A) = c * mass (v ᵥ* A) := by
  simp [mass, Matrix.smul_vecMul, Finset.mul_sum]

private theorem mass_vecMul_stoch {P : Matrix (Fin r) (Fin r) ℝ} (hP : ∀ x, ∑ x', P x x' = 1)
    (v : Fin r → ℝ) : mass (v ᵥ* P) = mass v := by
  simp only [mass, vecMul, dotProduct]
  rw [Finset.sum_comm]
  simp [← Finset.mul_sum, hP]

private theorem mass_vecMul_pow {P : Matrix (Fin r) (Fin r) ℝ} (hP : ∀ x, ∑ x', P x x' = 1)
    (k : ℕ) (v : Fin r → ℝ) : mass (v ᵥ* P ^ k) = mass v := by
  induction k generalizing v with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, mass_vecMul_stoch hP, ih]

/-- The standing assumptions at one parameter: positive stochastic transition and emission
matrices and a stationary probability vector. -/
private structure Good (P : Matrix (Fin r) (Fin r) ℝ) (e : Fin r → Fin K → ℝ) (π : Fin r → ℝ) :
    Prop where
  P_pos : ∀ x x', 0 < P x x'
  e_pos : ∀ x y, 0 < e x y
  P_sum : ∀ x, ∑ x', P x x' = 1
  e_sum : ∀ x, ∑ y, e x y = 1
  π_nonneg : ∀ x, 0 ≤ π x
  π_sum : ∑ x, π x = 1
  π_stat : π ᵥ* P = π

section GoodLemmas

variable {P : Matrix (Fin r) (Fin r) ℝ} {e : Fin r → Fin K → ℝ} {π : Fin r → ℝ}

private theorem Good.nonempty (hg : Good P e π) : Nonempty (Fin r) := by
  rcases isEmpty_or_nonempty (Fin r) with h | h
  · have := hg.π_sum
    simp at this
  · exact h

private theorem Good.P_nonneg (hg : Good P e π) (x x' : Fin r) : 0 ≤ P x x' :=
  (hg.P_pos x x').le

private theorem Good.e_nonneg (hg : Good P e π) (x : Fin r) (y : Fin K) : 0 ≤ e x y :=
  (hg.e_pos x y).le

private theorem Good.mass_π (hg : Good P e π) : mass π = 1 := hg.π_sum

private theorem Good.stat_pow (hg : Good P e π) (k : ℕ) : π ᵥ* P ^ k = π := by
  induction k with
  | zero => simp
  | succ k ih => rw [pow_succ, ← Matrix.vecMul_vecMul, ih, hg.π_stat]

private theorem Good.stat_apply (hg : Good P e π) (k : ℕ) (s : Fin r) :
    ∑ z, π z * (P ^ k) z s = π s := by
  have := congrFun (hg.stat_pow k) s
  simpa [vecMul, dotProduct] using this

private theorem Good.π_pos (hg : Good P e π) (s : Fin r) : 0 < π s := by
  obtain ⟨z, -, hz⟩ := Finset.exists_lt_of_sum_lt (s := Finset.univ) (f := fun _ => (0 : ℝ))
    (g := π) (by simp [hg.π_sum])
  rw [← hg.stat_apply 1 s]
  refine Finset.sum_pos' (fun i _ => mul_nonneg (hg.π_nonneg i) ?_) ⟨z, Finset.mem_univ _, ?_⟩
  · rw [pow_one]
    exact hg.P_nonneg i s
  · rw [pow_one]
    exact mul_pos hz (hg.P_pos z s)

private theorem Good.pow_nonneg (hg : Good P e π) (k : ℕ) (i j : Fin r) : 0 ≤ (P ^ k) i j := by
  induction k generalizing i with
  | zero => exact one_nonneg' i j
  | succ k ih =>
    exact (congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => (0 : ℝ) ≤ A i j) (pow_succ' P k)).mpr
      (matMul_nonneg hg.P_nonneg (fun i j => ih i) i j)

end GoodLemmas

private theorem exists_lower {ι : Type*} [Finite ι] (f : ι → ℝ) (hf : ∀ i, 0 < f i) :
    ∃ δ > 0, ∀ i, δ ≤ f i := by
  have := Fintype.ofFinite ι
  rcases isEmpty_or_nonempty ι with h | h
  · exact ⟨1, one_pos, fun i => isEmptyElim i⟩
  · obtain ⟨i0, -, hi0⟩ := Finset.exists_min_image Finset.univ f Finset.univ_nonempty
    exact ⟨f i0, hf i0, fun i => hi0 i (Finset.mem_univ _)⟩

/-- **Mixing.** The `g`-step transition probabilities are eventually at most `1 + ε` times the
stationary probabilities. -/
private theorem mixing {P : Matrix (Fin r) (Fin r) ℝ} {e : Fin r → Fin K → ℝ} {π : Fin r → ℝ}
    (hg : Good P e π) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ g in atTop, ∀ x s, (P ^ g) x s ≤ (1 + ε) * π s := by
  obtain ⟨x0⟩ := hg.nonempty
  obtain ⟨δ, hδ, hδP⟩ := exists_lower (fun q : Fin r × Fin r => P q.1 q.2)
    (fun q => hg.P_pos _ _)
  have hπ1 : ∀ z, π z ≤ 1 := fun z =>
    (Finset.single_le_sum (fun i _ => hg.π_nonneg i) (Finset.mem_univ z)).trans hg.π_sum.le
  have hδ1 : δ ≤ 1 := (hδP (x0, x0)).trans <|
    (Finset.single_le_sum (fun i _ => hg.P_nonneg x0 i) (Finset.mem_univ x0)).trans
      (hg.P_sum x0).le
  have hπδ : ∀ s, δ ≤ π s := fun s => by
    calc δ = ∑ z, π z * δ := by rw [← Finset.sum_mul, hg.π_sum, one_mul]
      _ ≤ ∑ z, π z * (P ^ 1) z s := Finset.sum_le_sum fun z _ =>
          mul_le_mul_of_nonneg_left (by rw [pow_one]; exact hδP (z, s)) (hg.π_nonneg z)
      _ = π s := hg.stat_apply 1 s
  have key : ∀ k x s, (P ^ k) x s ≤ π s + (1 - δ) ^ k := by
    intro k
    induction k with
    | zero =>
      intro x s
      have h : (P ^ 0) x s = if x = s then 1 else 0 :=
        (congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => A x s) (pow_zero P)).trans Matrix.one_apply
      rw [h, pow_zero]
      split_ifs <;> linarith [hg.π_nonneg s]
    | succ k ih =>
      intro x s
      have hcoef : ∀ z, 0 ≤ P x z - δ * π z := fun z => by
        nlinarith [hδP (x, z), hπ1 z, hg.π_nonneg z]
      calc (P ^ (k + 1)) x s = ∑ z, P x z * (P ^ k) z s := 
          (congrArg (fun A : Matrix (Fin r) (Fin r) ℝ => A x s) (pow_succ' P k)).trans
            Matrix.mul_apply
        _ = ∑ z, (P x z - δ * π z) * (P ^ k) z s + δ * ∑ z, π z * (P ^ k) z s := by
          rw [Finset.mul_sum, ← Finset.sum_add_distrib]
          exact Finset.sum_congr rfl fun z _ => by ring
        _ ≤ ∑ z, (P x z - δ * π z) * (π s + (1 - δ) ^ k) + δ * π s := by
          rw [hg.stat_apply k s]
          exact add_le_add (Finset.sum_le_sum fun z _ =>
            mul_le_mul_of_nonneg_left (ih z s) (hcoef z)) le_rfl
        _ = π s + (1 - δ) ^ (k + 1) := by
          rw [← Finset.sum_mul, Finset.sum_sub_distrib, ← Finset.mul_sum, hg.P_sum x, hg.π_sum]
          ring
  have ht : Tendsto (fun k => (1 - δ) ^ k) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_lt_one (by linarith) (by linarith)
  filter_upwards [ht.eventually (gt_mem_nhds (mul_pos hε hδ))] with k hk x s
  have h1 : ε * δ ≤ ε * π s := mul_le_mul_of_nonneg_left (hπδ s) hε.le
  calc (P ^ k) x s ≤ π s + (1 - δ) ^ k := key k x s
    _ ≤ (1 + ε) * π s := by nlinarith

/-! ### Sums over words -/

/-- The sum of `f` over all words of length `n`. -/
private def sumW {β : Type*} [AddCommMonoid β] : ℕ → (List (Fin K) → β) → β
  | 0, f => f []
  | n + 1, f => ∑ a, sumW n (fun w => f (a :: w))

private theorem sumW_eq {β : Type*} [AddCommMonoid β] :
    ∀ (n : ℕ) (f : List (Fin K) → β), sumW n f = ∑ y : Fin n → Fin K, f (List.ofFn y)
  | 0, f => by simp [sumW]
  | n + 1, f => by
    rw [sumW, ← (Fin.consEquiv fun _ => Fin K).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [sumW_eq n]
    simp [List.ofFn_succ]

private theorem sumW_append {β : Type*} [AddCommMonoid β] (n : ℕ) :
    ∀ (m : ℕ) (f : List (Fin K) → β),
      sumW (m + n) f = sumW m (fun u => sumW n (fun w => f (u ++ w)))
  | 0, f => by simp [sumW]
  | m + 1, f => by
    rw [Nat.add_right_comm, sumW, sumW]
    exact Finset.sum_congr rfl fun a _ => sumW_append n m _

private theorem sumW_comm {β : Type*} [AddCommMonoid β] (m n : ℕ)
    (h : List (Fin K) → List (Fin K) → β) :
    sumW m (fun u => sumW n (fun w => h u w)) = sumW n (fun w => sumW m (fun u => h u w)) := by
  simp only [sumW_eq]
  exact Finset.sum_comm

private theorem sumW_le {n : ℕ} {f g : List (Fin K) → ℝ} (h : ∀ w, f w ≤ g w) :
    sumW n f ≤ sumW n g := by
  rw [sumW_eq, sumW_eq]
  exact Finset.sum_le_sum fun y _ => h _

private theorem sumW_nonneg {n : ℕ} {f : List (Fin K) → ℝ} (h : ∀ w, 0 ≤ f w) :
    0 ≤ sumW n f := by
  rw [sumW_eq]
  exact Finset.sum_nonneg fun y _ => h _

private theorem sumW_mul_left (n : ℕ) (c : ℝ) (f : List (Fin K) → ℝ) :
    sumW n (fun w => c * f w) = c * sumW n f := by
  simp only [sumW_eq, Finset.mul_sum]

private theorem sumW_cs {n : ℕ} {f g : List (Fin K) → ℝ} (hf : ∀ w, 0 ≤ f w)
    (hg : ∀ w, 0 ≤ g w) : sumW n (fun w => √(f w * g w)) ≤ √(sumW n f * sumW n g) := by
  simp only [sumW_eq]
  simp_rw [Real.sqrt_mul (hf _)]
  rw [Real.sqrt_mul (Finset.sum_nonneg fun y _ => hf _)]
  exact Real.sum_sqrt_mul_sqrt_le _ (fun _ => hf _) (fun _ => hg _)

private theorem sumW_matMul_left (n : ℕ) (A : Matrix (Fin r) (Fin r) ℝ)
    (f : List (Fin K) → Matrix (Fin r) (Fin r) ℝ) :
    sumW n (fun w => A * f w) = A * sumW n f := by
  simp only [sumW_eq, Finset.mul_sum]

private theorem sumW_matMul_right (n : ℕ) (A : Matrix (Fin r) (Fin r) ℝ)
    (f : List (Fin K) → Matrix (Fin r) (Fin r) ℝ) :
    sumW n (fun w => f w * A) = sumW n f * A := by
  simp only [sumW_eq, Finset.sum_mul]

private theorem mass_sumW (n : ℕ) (v : Fin r → ℝ) (f : List (Fin K) → Matrix (Fin r) (Fin r) ℝ) :
    sumW n (fun w => mass (v ᵥ* f w)) = mass (v ᵥ* sumW n f) := by
  simp only [sumW_eq, mass, Matrix.vecMul_sum, Finset.sum_apply]
  exact Finset.sum_comm

/-! ### Word matrices -/

/-- One step of the forward recursion as a matrix: `P x x' e x' a`. -/
private def wB (P : Matrix (Fin r) (Fin r) ℝ) (e : Fin r → Fin K → ℝ) (a : Fin K) :
    Matrix (Fin r) (Fin r) ℝ :=
  Matrix.of fun i j => P i j * e j a

/-- The forward matrix of a word: the product of the one-step matrices of its symbols. -/
private def Mw (P : Matrix (Fin r) (Fin r) ℝ) (e : Fin r → Fin K → ℝ) :
    List (Fin K) → Matrix (Fin r) (Fin r) ℝ
  | [] => 1
  | a :: w => wB P e a * Mw P e w

private theorem Mw_append (P : Matrix (Fin r) (Fin r) ℝ) (e : Fin r → Fin K → ℝ) :
    ∀ u w : List (Fin K), Mw P e (u ++ w) = Mw P e u * Mw P e w
  | [], w => by simp [Mw]
  | a :: u, w => by rw [List.cons_append, Mw, Mw, Mw_append P e u w, Matrix.mul_assoc]

private theorem Mw_nonneg {P : Matrix (Fin r) (Fin r) ℝ} {e : Fin r → Fin K → ℝ}
    (hP : ∀ i j, 0 ≤ P i j) (he : ∀ i a, 0 ≤ e i a) :
    ∀ (w : List (Fin K)) (i j : Fin r), 0 ≤ Mw P e w i j
  | [], i, j => one_nonneg' i j
  | a :: w, i, j => by
    rw [Mw]
    exact matMul_nonneg (fun i j => mul_nonneg (hP i j) (he j a)) (Mw_nonneg hP he w) i j

private theorem sum_wB {P : Matrix (Fin r) (Fin r) ℝ} {e : Fin r → Fin K → ℝ}
    (he : ∀ x, ∑ y, e x y = 1) : ∑ a, wB P e a = P := by
  ext i j
  simp [wB, Matrix.sum_apply, ← Finset.mul_sum, he]

private theorem sumW_Mw {P : Matrix (Fin r) (Fin r) ℝ} {e : Fin r → Fin K → ℝ}
    (he : ∀ x, ∑ y, e x y = 1) : ∀ g : ℕ, sumW g (Mw P e) = P ^ g
  | 0 => by simp [sumW, Mw]
  | g + 1 => by
    rw [sumW]
    simp only [Mw]
    simp only [sumW_matMul_left, sumW_Mw he g, ← Finset.sum_mul, sum_wB he, pow_succ']

end Aux

/-! ### Exponential decay of the Hellinger affinity -/

section Affinity

open Matrix

variable {r K : ℕ} {P P' : Matrix (Fin r) (Fin r) ℝ} {e e' : Fin r → Fin K → ℝ}
  {π π' : Fin r → ℝ}

/-- The Hellinger affinity of the word laws of length `n` started from `v` and `v'`. -/
private noncomputable def affV (P : Matrix (Fin r) (Fin r) ℝ) (e : Fin r → Fin K → ℝ)
    (P' : Matrix (Fin r) (Fin r) ℝ) (e' : Fin r → Fin K → ℝ) (v v' : Fin r → ℝ) (n : ℕ) : ℝ :=
  sumW n (fun u => √(mass (v ᵥ* Mw P e u) * mass (v' ᵥ* Mw P' e' u)))

private theorem affV_nonneg (v v' : Fin r → ℝ) (n : ℕ) : 0 ≤ affV P e P' e' v v' n :=
  sumW_nonneg fun _ => Real.sqrt_nonneg _

/-- Cauchy–Schwarz over a gap: summing out the symbols of a gap of length `g` replaces the gap by
`P ^ g`. -/
private theorem gapCS (hg : Good P e π) (hg' : Good P' e' π') {v v' : Fin r → ℝ}
    (hv : ∀ s, 0 ≤ v s) (hv' : ∀ s, 0 ≤ v' s) {W W' : Matrix (Fin r) (Fin r) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) (hW' : ∀ i j, 0 ≤ W' i j) (g : ℕ) :
    sumW g (fun u => √(mass (v ᵥ* (Mw P e u * W)) * mass (v' ᵥ* (Mw P' e' u * W')))) ≤
      √(mass (v ᵥ* (P ^ g * W)) * mass (v' ᵥ* (P' ^ g * W'))) := by
  refine (sumW_cs (fun u => mass_nonneg (vecMul_nonneg hv
      (matMul_nonneg (Mw_nonneg hg.P_nonneg hg.e_nonneg u) hW)))
    (fun u => mass_nonneg (vecMul_nonneg hv'
      (matMul_nonneg (Mw_nonneg hg'.P_nonneg hg'.e_nonneg u) hW')))).trans (le_of_eq ?_)
  rw [mass_sumW, mass_sumW, sumW_matMul_right, sumW_matMul_right, sumW_Mw hg.e_sum,
    sumW_Mw hg'.e_sum]

private theorem mix_mass {v : Fin r → ℝ} (hv : ∀ s, 0 ≤ v s) {A W : Matrix (Fin r) (Fin r) ℝ}
    (hW : ∀ i j, 0 ≤ W i j) {c : ℝ} (hmix : ∀ x s, A x s ≤ c * π s) :
    mass (v ᵥ* (A * W)) ≤ c * mass v * mass (π ᵥ* W) := by
  rw [← Matrix.vecMul_vecMul]
  calc mass ((v ᵥ* A) ᵥ* W) ≤ mass (((c * mass v) • π) ᵥ* W) := by
        refine mass_vecMul_le hW fun s => ?_
        have h : ∑ x, v x * A x s ≤ ∑ x, v x * (c * π s) :=
          Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hmix x s) (hv x)
        calc (v ᵥ* A) s = ∑ x, v x * A x s := rfl
          _ ≤ ∑ x, v x * (c * π s) := h
          _ = ((c * mass v) • π) s := by
            rw [Pi.smul_apply, smul_eq_mul, mass, ← Finset.sum_mul]
            ring
    _ = c * mass v * mass (π ᵥ* W) := mass_smul_vecMul _ _ _

/-- One gap of length `g` followed by one block of length `L`. -/
private theorem superblock (hg : Good P e π) (hg' : Good P' e' π') {ε : ℝ} (hε : 0 ≤ ε)
    {g : ℕ} (hmix : ∀ x s, (P ^ g) x s ≤ (1 + ε) * π s)
    (hmix' : ∀ x s, (P' ^ g) x s ≤ (1 + ε) * π' s) (L : ℕ) {v v' : Fin r → ℝ}
    (hv : ∀ s, 0 ≤ v s) (hv' : ∀ s, 0 ≤ v' s) :
    affV P e P' e' v v' (g + L) ≤
      (1 + ε) * affV P e P' e' π π' L * √(mass v * mass v') := by
  rw [affV, sumW_append]
  simp only [Mw_append]
  rw [sumW_comm]
  calc _ ≤ sumW L (fun w => √(mass (v ᵥ* (P ^ g * Mw P e w)) *
        mass (v' ᵥ* (P' ^ g * Mw P' e' w)))) :=
        sumW_le fun w => gapCS hg hg' hv hv' (Mw_nonneg hg.P_nonneg hg.e_nonneg w)
          (Mw_nonneg hg'.P_nonneg hg'.e_nonneg w) g
    _ ≤ sumW L (fun w => ((1 + ε) * √(mass v * mass v')) *
        √(mass (π ᵥ* Mw P e w) * mass (π' ᵥ* Mw P' e' w))) := sumW_le fun w => ?_
    _ = _ := by rw [sumW_mul_left, affV]; ring
  have hX := mix_mass hv (Mw_nonneg hg.P_nonneg hg.e_nonneg w) hmix
  have hY := mix_mass hv' (Mw_nonneg hg'.P_nonneg hg'.e_nonneg w) hmix'
  have hp := mass_nonneg (vecMul_nonneg hg.π_nonneg (Mw_nonneg hg.P_nonneg hg.e_nonneg w))
  have hq := mass_nonneg (vecMul_nonneg hg'.π_nonneg (Mw_nonneg hg'.P_nonneg hg'.e_nonneg w))
  have hmv := mass_nonneg hv
  have hmv' := mass_nonneg hv'
  have hX0 := mass_nonneg (vecMul_nonneg hv (matMul_nonneg (hg.pow_nonneg g)
    (Mw_nonneg hg.P_nonneg hg.e_nonneg w)))
  calc √(mass (v ᵥ* (P ^ g * Mw P e w)) * mass (v' ᵥ* (P' ^ g * Mw P' e' w))) ≤
      √(((1 + ε) * mass v * mass (π ᵥ* Mw P e w)) *
        ((1 + ε) * mass v' * mass (π' ᵥ* Mw P' e' w))) :=
        Real.sqrt_le_sqrt (mul_le_mul hX hY (mass_nonneg (vecMul_nonneg hv'
          (matMul_nonneg (hg'.pow_nonneg g) (Mw_nonneg hg'.P_nonneg hg'.e_nonneg w))))
          (by positivity))
    _ = ((1 + ε) * √(mass v * mass v')) *
        √(mass (π ᵥ* Mw P e w) * mass (π' ᵥ* Mw P' e' w)) := by
      rw [show ((1 + ε) * mass v * mass (π ᵥ* Mw P e w)) *
          ((1 + ε) * mass v' * mass (π' ᵥ* Mw P' e' w)) = (1 + ε) ^ 2 *
          ((mass v * mass v') * (mass (π ᵥ* Mw P e w) * mass (π' ᵥ* Mw P' e' w))) by ring,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by linarith),
        Real.sqrt_mul (by positivity)]
      ring

private theorem iterate_blocks (hg : Good P e π) (hg' : Good P' e' π') {ε : ℝ} (hε : 0 ≤ ε)
    {g : ℕ} (hmix : ∀ x s, (P ^ g) x s ≤ (1 + ε) * π s)
    (hmix' : ∀ x s, (P' ^ g) x s ≤ (1 + ε) * π' s) (L : ℕ) :
    ∀ (k : ℕ) {v v' : Fin r → ℝ}, (∀ s, 0 ≤ v s) → (∀ s, 0 ≤ v' s) →
      affV P e P' e' v v' (k * (g + L)) ≤
        ((1 + ε) * affV P e P' e' π π' L) ^ k * √(mass v * mass v')
  | 0, v, v', _, _ => by simp [affV, sumW, Mw]
  | k + 1, v, v', hv, hv' => by
    have ha := affV_nonneg (P := P) (e := e) (P' := P') (e' := e') π π' L
    rw [affV, show (k + 1) * (g + L) = (g + L) + k * (g + L) by ring, sumW_append]
    simp only [Mw_append, ← Matrix.vecMul_vecMul]
    calc _ ≤ sumW (g + L) (fun u => ((1 + ε) * affV P e P' e' π π' L) ^ k *
          √(mass (v ᵥ* Mw P e u) * mass (v' ᵥ* Mw P' e' u))) :=
          sumW_le fun u => iterate_blocks hg hg' hε hmix hmix' L k
            (vecMul_nonneg hv (Mw_nonneg hg.P_nonneg hg.e_nonneg u))
            (vecMul_nonneg hv' (Mw_nonneg hg'.P_nonneg hg'.e_nonneg u))
      _ = ((1 + ε) * affV P e P' e' π π' L) ^ k * affV P e P' e' v v' (g + L) := by
          rw [sumW_mul_left]
          rfl
      _ ≤ ((1 + ε) * affV P e P' e' π π' L) ^ k *
          ((1 + ε) * affV P e P' e' π π' L * √(mass v * mass v')) :=
          mul_le_mul_of_nonneg_left (superblock hg hg' hε hmix hmix' L hv hv')
            (pow_nonneg (mul_nonneg (by linarith) ha) _)
      _ = _ := by ring

private theorem drop (hg : Good P e π) (hg' : Good P' e' π') {v v' : Fin r → ℝ}
    (hv : ∀ s, 0 ≤ v s) (hv' : ∀ s, 0 ≤ v' s) (R : ℕ) :
    affV P e P' e' v v' R ≤ √(mass v * mass v') := by
  have h := gapCS hg hg' hv hv' (W := 1) (W' := 1) one_nonneg' one_nonneg' R
  simp only [Matrix.mul_one, mass_vecMul_pow hg.P_sum, mass_vecMul_pow hg'.P_sum] at h
  exact h

private theorem aff_total (hg : Good P e π) (hg' : Good P' e' π') {ε : ℝ} (hε : 0 ≤ ε)
    {g : ℕ} (hmix : ∀ x s, (P ^ g) x s ≤ (1 + ε) * π s)
    (hmix' : ∀ x s, (P' ^ g) x s ≤ (1 + ε) * π' s) (L N : ℕ) :
    affV P e P' e' π π' N ≤ ((1 + ε) * affV P e P' e' π π' L) ^ (N / (g + L)) := by
  have hN : (g + L) * (N / (g + L)) + N % (g + L) = N := Nat.div_add_mod N (g + L)
  calc affV P e P' e' π π' N = affV P e P' e' π π' ((g + L) * (N / (g + L)) + N % (g + L)) := by
        rw [hN]
    _ = sumW (N / (g + L) * (g + L)) (fun u => affV P e P' e' (π ᵥ* Mw P e u)
          (π' ᵥ* Mw P' e' u) (N % (g + L))) := by
        rw [affV, sumW_append, Nat.mul_comm (g + L)]
        simp only [affV, Mw_append, Matrix.vecMul_vecMul]
    _ ≤ sumW (N / (g + L) * (g + L)) (fun u => √(mass (π ᵥ* Mw P e u) *
          mass (π' ᵥ* Mw P' e' u))) :=
        sumW_le fun u => drop hg hg' (vecMul_nonneg hg.π_nonneg (Mw_nonneg hg.P_nonneg
          hg.e_nonneg u)) (vecMul_nonneg hg'.π_nonneg (Mw_nonneg hg'.P_nonneg hg'.e_nonneg u)) _
    _ ≤ ((1 + ε) * affV P e P' e' π π' L) ^ (N / (g + L)) * √(mass π * mass π') :=
        iterate_blocks hg hg' hε hmix hmix' L _ hg.π_nonneg hg'.π_nonneg
    _ = _ := by rw [hg.mass_π, hg'.mass_π]; simp

private theorem expo {c : ℝ} (hc0 : 0 ≤ c) (hc1 : c < 1) {G : ℕ} (hG : 0 < G) :
    ∃ C μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ N, c ^ (N / G) ≤ C * μ ^ N := by
  set m := max c (1 / 2)
  have hm0 : 0 < m := lt_max_of_lt_right (by norm_num)
  have hm1 : m < 1 := max_lt hc1 (by norm_num)
  set μ := m ^ ((G : ℝ)⁻¹)
  have hμ0 : 0 < μ := Real.rpow_pos_of_pos hm0 _
  have hμ1 : μ < 1 := Real.rpow_lt_one hm0.le hm1 (by positivity)
  have hμG : μ ^ G = m := Real.rpow_inv_natCast_pow hm0.le hG.ne'
  refine ⟨m⁻¹, μ, hμ0, hμ1, fun N => ?_⟩
  have hNle : N ≤ G * (N / G) + G := by
    have h1 := Nat.div_add_mod N G
    have h2 := Nat.mod_lt N hG
    generalize G * (N / G) = t at h1 ⊢
    generalize N % G = s at h1 h2
    omega
  calc c ^ (N / G) ≤ m ^ (N / G) := pow_le_pow_left₀ hc0 (le_max_left _ _) _
    _ = μ ^ (G * (N / G)) := by rw [pow_mul, hμG]
    _ = m⁻¹ * μ ^ (G * (N / G) + G) := by
      rw [pow_add, hμG, mul_comm (μ ^ _) m, ← mul_assoc, inv_mul_cancel₀ hm0.ne', one_mul]
    _ ≤ m⁻¹ * μ ^ N :=
      mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one hμ0.le hμ1.le hNle) (inv_nonneg.2 hm0.le)

private theorem sum_sqrt_lt_one {ι : Type*} [Fintype ι] (p q : ι → ℝ) (hp : ∀ i, 0 ≤ p i)
    (hq : ∀ i, 0 ≤ q i) (hsp : ∑ i, p i = 1) (hsq : ∑ i, q i = 1) (i0 : ι)
    (hne : p i0 ≠ q i0) : ∑ i, √(p i * q i) < 1 := by
  have hsq2 : ∀ i, (√(p i) - √(q i)) ^ 2 = p i + q i - 2 * √(p i * q i) := fun i => by
    rw [sub_sq, Real.sq_sqrt (hp _), Real.sq_sqrt (hq _), Real.sqrt_mul (hp _)]
    ring
  have hpos : 0 < ∑ i, (√(p i) - √(q i)) ^ 2 := by
    refine Finset.sum_pos' (fun i _ => sq_nonneg _) ⟨i0, Finset.mem_univ _, ?_⟩
    have h : √(p i0) - √(q i0) ≠ 0 :=
      sub_ne_zero.2 fun h => hne ((Real.sqrt_inj (hp _) (hq _)).1 h)
    exact lt_of_le_of_ne (sq_nonneg _) (Ne.symm (pow_ne_zero 2 h))
  rw [Finset.sum_congr rfl fun i _ => hsq2 i, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, hsp, hsq] at hpos
  linarith

private theorem aff_lt_one (hg : Good P e π) (hg' : Good P' e' π') {L : ℕ} (y0 : Fin L → Fin K)
    (hne : mass (π ᵥ* Mw P e (List.ofFn y0)) ≠ mass (π' ᵥ* Mw P' e' (List.ofFn y0))) :
    affV P e P' e' π π' L < 1 := by
  have hsum : sumW L (fun w => mass (π ᵥ* Mw P e w)) = 1 := by
    rw [mass_sumW, sumW_Mw hg.e_sum, mass_vecMul_pow hg.P_sum, hg.mass_π]
  have hsum' : sumW L (fun w => mass (π' ᵥ* Mw P' e' w)) = 1 := by
    rw [mass_sumW, sumW_Mw hg'.e_sum, mass_vecMul_pow hg'.P_sum, hg'.mass_π]
  rw [sumW_eq] at hsum hsum'
  rw [affV, sumW_eq]
  exact sum_sqrt_lt_one _ _
    (fun y => mass_nonneg (vecMul_nonneg hg.π_nonneg (Mw_nonneg hg.P_nonneg hg.e_nonneg _)))
    (fun y => mass_nonneg (vecMul_nonneg hg'.π_nonneg (Mw_nonneg hg'.P_nonneg hg'.e_nonneg _)))
    hsum hsum' y0 hne

/-- **Exponential decay of the affinity** of two parameters whose laws differ on some word. -/
private theorem affinity_decay (hg : Good P e π) (hg' : Good P' e' π') {L : ℕ} (hL : 0 < L)
    (y0 : Fin L → Fin K)
    (hne : mass (π ᵥ* Mw P e (List.ofFn y0)) ≠ mass (π' ᵥ* Mw P' e' (List.ofFn y0))) :
    ∃ C μ : ℝ, 0 < μ ∧ μ < 1 ∧ ∀ N, affV P e P' e' π π' N ≤ C * μ ^ N := by
  set a := affV P e P' e' π π' L
  have ha1 : a < 1 := aff_lt_one hg hg' y0 hne
  have ha0 : 0 ≤ a := affV_nonneg π π' L
  have hε : 0 < (1 - a) / 2 := by linarith
  have hc : (1 + (1 - a) / 2) * a < 1 := by nlinarith
  obtain ⟨g, hg1, hg2⟩ := ((mixing hg hε).and (mixing hg' hε)).exists
  obtain ⟨C, μ, hμ0, hμ1, hCμ⟩ := expo (by positivity) hc (G := g + L) (by omega)
  exact ⟨C, μ, hμ0, hμ1, fun N => (aff_total hg hg' hε.le hg1 hg2 L N).trans (hCμ N)⟩

end Affinity

/-! ### Likelihoods as forward matrices -/

section Bridge

open Matrix Cslib.MachineLearning.Sequence.HiddenMarkov

variable {r K : ℕ}

private theorem forward_eq_Mw {P : Fin r → Fin r → ℝ} {e : Fin r → Fin K → ℝ}
    {π : Fin r → ℝ} (hst : π ᵥ* Matrix.of P = π) (x : ℕ → Fin K) :
    ∀ t, forward (⟨π, P, e⟩ : HMM (Fin r) (Fin K) ℝ) x t =
      π ᵥ* Mw (Matrix.of P) e (List.ofFn fun i : Fin (t + 1) => x i)
  | 0 => by
    funext s
    have h := congrFun hst s
    simp only [vecMul, dotProduct, Matrix.of_apply] at h
    simp only [forward, List.ofFn_succ, List.ofFn_zero, Fin.val_zero, Mw, Matrix.mul_one, wB,
      vecMul, dotProduct, Matrix.of_apply]
    rw [← h, Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring
  | t + 1 => by
    funext s
    rw [List.ofFn_succ', List.concat_eq_append, Mw_append, ← Matrix.vecMul_vecMul]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [← forward_eq_Mw hst x t]
    simp only [forward, Mw, Matrix.mul_one, wB, vecMul, dotProduct, Matrix.of_apply]
    rw [Finset.sum_mul]
    exact Finset.sum_congr rfl fun i _ => by ring

private theorem lik_eq {P : Fin r → Fin r → ℝ} {e : Fin r → Fin K → ℝ}
    {π : Fin r → ℝ} (hst : π ᵥ* Matrix.of P = π) (x : ℕ → Fin K) (n : ℕ) :
    likelihood (⟨π, P, e⟩ : HMM (Fin r) (Fin K) ℝ) x n =
      mass (π ᵥ* Mw (Matrix.of P) e (List.ofFn fun i : Fin (n + 1) => x i)) := by
  rw [likelihood_eq_sum_forward, forward_eq_Mw hst]
  rfl

private theorem likelihood_pos [Nonempty (Fin r)] {π : Fin r → ℝ} {P : Fin r → Fin r → ℝ}
    {e : Fin r → Fin K → ℝ} (hπ : ∀ x, 0 < π x) (hP : ∀ x y, 0 < P x y)
    (he : ∀ x y, 0 < e x y) (x : ℕ → Fin K) (n : ℕ) :
    0 < likelihood (⟨π, P, e⟩ : HMM (Fin r) (Fin K) ℝ) x n := by
  unfold likelihood
  refine Finset.sum_pos (fun z _ => ?_) Finset.univ_nonempty
  rw [pathProb_eq_prod]
  exact mul_pos (mul_pos (hπ _) (Finset.prod_pos fun t _ => hP _ _))
    (Finset.prod_pos fun t _ => he _ _)

private theorem likelihood_le {π π' : Fin r → ℝ} {P P' : Fin r → Fin r → ℝ}
    {e e' : Fin r → Fin K → ℝ} {c : ℝ} (hc : 0 ≤ c) (hπ : ∀ x, 0 ≤ π x)
    (hP : ∀ x y, 0 ≤ P x y) (he : ∀ x y, 0 ≤ e x y) (hP' : ∀ x y, 0 ≤ P' x y)
    (he' : ∀ x y, 0 ≤ e' x y) (hπc : ∀ x, π' x ≤ c * π x)
    (hPc : ∀ x y, P' x y ≤ c * P x y) (hec : ∀ x y, e' x y ≤ c * e x y) (x : ℕ → Fin K)
    (n : ℕ) :
    likelihood (⟨π', P', e'⟩ : HMM (Fin r) (Fin K) ℝ) x n ≤
      c ^ (2 * n + 2) * likelihood (⟨π, P, e⟩ : HMM (Fin r) (Fin K) ℝ) x n := by
  unfold likelihood
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun z _ => ?_
  rw [pathProb_eq_prod, pathProb_eq_prod]
  have h1 : ∏ t : Fin n, P' (z t.castSucc) (z t.succ) ≤
      c ^ n * ∏ t : Fin n, P (z t.castSucc) (z t.succ) := by
    calc _ ≤ ∏ t : Fin n, c * P (z t.castSucc) (z t.succ) :=
          Finset.prod_le_prod₀ (fun t _ => hP' _ _) (fun t _ => hPc _ _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
  have h2 : ∏ t : Fin (n + 1), e' (z t) (x t) ≤
      c ^ (n + 1) * ∏ t : Fin (n + 1), e (z t) (x t) := by
    calc _ ≤ ∏ t : Fin (n + 1), c * e (z t) (x t) :=
          Finset.prod_le_prod₀ (fun t _ => he' _ _) (fun t _ => hec _ _)
      _ = _ := by rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin]
  have hp1 : 0 ≤ ∏ t : Fin n, P (z t.castSucc) (z t.succ) := Finset.prod_nonneg fun t _ => hP _ _
  have hp2 : 0 ≤ ∏ t : Fin (n + 1), e (z t) (x t) := Finset.prod_nonneg fun t _ => he _ _
  have hπz := hπ (z 0)
  calc π' (z 0) * (∏ t : Fin n, P' (z t.castSucc) (z t.succ)) *
        ∏ t : Fin (n + 1), e' (z t) (x t) ≤
      (c * π (z 0)) * (c ^ n * ∏ t : Fin n, P (z t.castSucc) (z t.succ)) *
        (c ^ (n + 1) * ∏ t : Fin (n + 1), e (z t) (x t)) :=
      mul_le_mul (mul_le_mul (hπc _) h1 (Finset.prod_nonneg fun t _ => hP' _ _)
          (by positivity)) h2 (Finset.prod_nonneg fun t _ => he' _ _) (by positivity)
    _ = _ := by ring

/-- The probability of an event that depends on the first `n + 1` observations, as a sum over the
cylinders. -/
private theorem real_setOf_word {P : Fin r → Fin r → ℝ} {e : Fin r → Fin K → ℝ}
    {π : Fin r → ℝ} (hst : π ᵥ* Matrix.of P = π) (Q : MeasureTheory.Measure (ℕ → Fin K))
    [MeasureTheory.IsFiniteMeasure Q]
    (hQ : ∀ (n : ℕ) (y : ℕ → Fin K), Q.real {ω | ∀ i : Fin (n + 1), ω i = y i} =
      likelihood (⟨π, P, e⟩ : HMM (Fin r) (Fin K) ℝ) y n)
    (ω0 : ℕ → Fin K) (n : ℕ) (S : List (Fin K) → Prop) [DecidablePred S] :
    Q.real {ω | S (List.ofFn fun i : Fin (n + 1) => ω i)} =
      ∑ y : Fin (n + 1) → Fin K,
        if S (List.ofFn y) then mass (π ᵥ* Mw (Matrix.of P) e (List.ofFn y)) else 0 := by
  set C : (Fin (n + 1) → Fin K) → Set (ℕ → Fin K) := fun y => {ω | ∀ i : Fin (n + 1), ω i = y i}
  have hset : {ω | S (List.ofFn fun i : Fin (n + 1) => ω i)} =
      ⋃ y ∈ Finset.univ.filter (fun y => S (List.ofFn y)), C y := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and,
      C, exists_prop]
    constructor
    · intro h
      exact ⟨fun i => ω i, h, fun i => rfl⟩
    · rintro ⟨y, hy, hωy⟩
      have : (fun i : Fin (n + 1) => ω i) = y := funext hωy
      rwa [this]
  have hdisj : Set.PairwiseDisjoint (((Finset.univ.filter fun y => S (List.ofFn y)) :
      Finset (Fin (n + 1) → Fin K)) : Set (Fin (n + 1) → Fin K)) C := by
    intro y _ y' _ hne
    exact Set.disjoint_left.2 fun ω h1 h2 => hne (funext fun i => (h1 i).symm.trans (h2 i))
  have hmeas : ∀ y ∈ Finset.univ.filter (fun y => S (List.ofFn y)), MeasurableSet (C y) := by
    intro y _
    simp only [C, Set.ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hm : Measurable fun f : ℕ → Fin K => f i := measurable_pi_apply _
    have h := (measurableSet_singleton (y i)).preimage hm
    exact h
  rw [hset, MeasureTheory.measureReal_biUnion_finset hdisj hmeas, Finset.sum_filter]
  refine Finset.sum_congr rfl fun y _ => ?_
  split_ifs with h
  · let x : ℕ → Fin K := fun i => if hi : i < n + 1 then y ⟨i, hi⟩ else ω0 i
    have hx : ∀ i : Fin (n + 1), x i = y i := fun i => by
      simp only [x]
      split_ifs with hi
      · rfl
      · exact absurd i.isLt hi
    have hC : C y = {ω | ∀ i : Fin (n + 1), ω i = x i} := by
      ext ω
      simp only [C, Set.mem_ofPred_eq, hx]
    rw [hC, hQ, lik_eq hst, show (fun i : Fin (n + 1) => x i) = y from funext hx]
  · rfl

end Bridge

section Proof

open Matrix

private theorem good_of_mem {p r K : ℕ} {M : HMMFamily p r K} (hM : M.Regular)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) : Good (Matrix.of (M.P θ)) (M.e θ) (M.π θ) where
  P_pos := hM.P_pos θ hθ
  e_pos := hM.e_pos θ hθ
  P_sum := hM.P_sum θ hθ
  e_sum := hM.e_sum θ hθ
  π_nonneg := hM.π_nonneg θ hθ
  π_sum := hM.π_sum θ hθ
  π_stat := funext fun x' => by simpa [vecMul, dotProduct] using hM.π_stationary θ hθ x'

private theorem lik_toHMM {p r K : ℕ} {M : HMMFamily p r K} (hM : M.Regular)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (x : ℕ → Fin K) (n : ℕ) :
    likelihood (M.toHMM θ) x n =
      mass (M.π θ ᵥ* Mw (Matrix.of (M.P θ)) (M.e θ) (List.ofFn fun i : Fin (n + 1) => x i)) :=
  lik_eq (good_of_mem hM hθ).π_stat x n

/-- Near a parameter `θ` not equivalent to `θ*`, almost surely all likelihoods are eventually
smaller than the likelihood of `θ*`. -/
private theorem local_bound {p r K : ℕ} (M : HMMFamily p r K) (hM : M.Regular)
    {θstar : EuclideanSpace ℝ (Fin p)} (hθs : θstar ∈ M.Θ) (Q : Measure (ℕ → Fin K))
    [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q) (ω0 : ℕ → Fin K)
    {θ : EuclideanSpace ℝ (Fin p)} (hθ : θ ∈ M.Θ) (hne : ¬ M.Equiv θ θstar) :
    ∃ U ∈ 𝓝 θ, ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ∀ θ' ∈ U, θ' ∈ M.Θ →
      likelihood (M.toHMM θ') ω n < likelihood (M.toHMM θstar) ω n := by
  classical
  have hg := good_of_mem hM hθ
  have hgs := good_of_mem hM hθs
  have := hg.nonempty
  obtain ⟨n0, y, hy⟩ : ∃ n y, likelihood (M.toHMM θ) y n ≠ likelihood (M.toHMM θstar) y n := by
    by_contra h
    push Not at h
    exact hne h
  have hy' : mass (M.π θ ᵥ* Mw (Matrix.of (M.P θ)) (M.e θ)
        (List.ofFn fun i : Fin (n0 + 1) => y i)) ≠
      mass (M.π θstar ᵥ* Mw (Matrix.of (M.P θstar)) (M.e θstar)
        (List.ofFn fun i : Fin (n0 + 1) => y i)) := by
    rw [← lik_toHMM hM hθ, ← lik_toHMM hM hθs]
    exact hy
  obtain ⟨C, μ, hμ0, hμ1, hC⟩ := affinity_decay hg hgs (Nat.succ_pos n0) _ hy'
  set ν := √μ with hν
  have hν0 : 0 < ν := Real.sqrt_pos.2 hμ0
  have hν1 : ν < 1 := by
    rw [hν, Real.sqrt_lt' one_pos]
    simpa using hμ1
  have hνμ : ν ^ 2 = μ := Real.sq_sqrt hμ0.le
  -- the events where the likelihood of `θ` is not exponentially smaller
  set B : ℕ → Set (ℕ → Fin K) := fun n => {ω | ν ^ (2 * n) *
    likelihood (M.toHMM θstar) ω n ≤ likelihood (M.toHMM θ) ω n} with hB
  have hBn : ∀ n, Q.real (B n) ≤ C * μ * ν ^ n := by
    intro n
    set S : List (Fin K) → Prop := fun w => ν ^ (2 * n) *
      mass (M.π θstar ᵥ* Mw (Matrix.of (M.P θstar)) (M.e θstar) w) ≤
      mass (M.π θ ᵥ* Mw (Matrix.of (M.P θ)) (M.e θ) w) with hS
    have h1 : Q.real (B n) = ∑ y : Fin (n + 1) → Fin K, if S (List.ofFn y) then
        mass (M.π θstar ᵥ* Mw (Matrix.of (M.P θstar)) (M.e θstar) (List.ofFn y)) else 0 := by
      have hBeq : B n = {ω | S (List.ofFn fun i : Fin (n + 1) => ω i)} := by
        ext ω
        simp only [hB, hS, Set.mem_ofPred_eq]
        rw [lik_toHMM hM hθ, lik_toHMM hM hθs]
      rw [hBeq]
      exact real_setOf_word hgs.π_stat Q hQ ω0 n S
    have h2 : Q.real (B n) * ν ^ n ≤ affV (Matrix.of (M.P θ)) (M.e θ) (Matrix.of (M.P θstar))
        (M.e θstar) (M.π θ) (M.π θstar) (n + 1) := by
      rw [h1]
      unfold affV
      rw [sumW_eq, Finset.sum_mul]
      refine Finset.sum_le_sum fun y _ => ?_
      have hp := mass_nonneg (vecMul_nonneg hg.π_nonneg
        (Mw_nonneg hg.P_nonneg hg.e_nonneg (List.ofFn y)))
      have hq := mass_nonneg (vecMul_nonneg hgs.π_nonneg
        (Mw_nonneg hgs.P_nonneg hgs.e_nonneg (List.ofFn y)))
      split_ifs with h
      · simp only [hS] at h
        refine Real.le_sqrt_of_sq_le ?_
        have hpow : ν ^ (2 * n) = (ν ^ n) ^ 2 := by ring
        rw [hpow] at h
        nlinarith
      · rw [zero_mul]
        exact Real.sqrt_nonneg _
    have h3 := hC (n + 1)
    have hνn : 0 < ν ^ n := pow_pos hν0 n
    have h4 : C * μ ^ (n + 1) = (C * μ * ν ^ n) * ν ^ n := by
      rw [← hνμ]
      ring
    exact le_of_mul_le_mul_right ((h2.trans h3).trans h4.le) hνn
  have hsum : ∑' n, Q (B n) ≠ ⊤ := by
    have hnn : ∀ n, 0 ≤ C * μ * ν ^ n := fun n => MeasureTheory.measureReal_nonneg.trans (hBn n)
    have hsm : Summable fun n => C * μ * ν ^ n :=
      (summable_geometric_of_lt_one hν0.le hν1).mul_left (C * μ)
    refine ne_top_of_le_ne_top (b := ∑' n, ENNReal.ofReal (C * μ * ν ^ n)) ?_ ?_
    · rw [← ENNReal.ofReal_tsum_of_nonneg hnn hsm]
      exact ENNReal.ofReal_ne_top
    · refine tsum_le_tsum fun n => ?_
      rw [← ENNReal.ofReal_toReal (measure_ne_top Q (B n)), ← measureReal_def]
      exact ENNReal.ofReal_le_ofReal (hBn n)
  have hBC := ae_eventually_notMem hsum
  -- the perturbation factor
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = (1 + ν⁻¹) / 2 := ⟨_, rfl⟩
  have hνinv : 1 < ν⁻¹ := (one_lt_inv₀ hν0).2 hν1
  have hc1 : 1 < c := by rw [hc]; linarith
  have hcν : c * ν < 1 := by
    rw [hc, show (1 + ν⁻¹) / 2 * ν = (ν + ν⁻¹ * ν) / 2 by ring, inv_mul_cancel₀ hν0.ne']
    linarith
  have hdet : ∀ᶠ n in atTop, c ^ (2 * n + 2) * ν ^ (2 * n) < 1 := by
    have hlim : Tendsto (fun n : ℕ => c ^ 2 * ((c * ν) ^ 2) ^ n) atTop (𝓝 (c ^ 2 * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity)
        (pow_lt_one₀ (by positivity) hcν two_ne_zero)).const_mul _
    rw [mul_zero] at hlim
    filter_upwards [hlim.eventually (gt_mem_nhds one_pos)] with n hn
    calc c ^ (2 * n + 2) * ν ^ (2 * n) = c ^ 2 * ((c * ν) ^ 2) ^ n := by ring
      _ < 1 := hn
  have hev : ∀ᶠ θ' in 𝓝[M.Θ] θ, (∀ x, M.π θ' x < c * M.π θ x) ∧
      (∀ x x', M.P θ' x x' < c * M.P θ x x') ∧ (∀ x a, M.e θ' x a < c * M.e θ x a) := by
    refine (Filter.eventually_all.2 fun x => ?_).and
      ((Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun x' => ?_).and
        (Filter.eventually_all.2 fun x => Filter.eventually_all.2 fun a => ?_))
    · exact (hM.contπ x θ hθ).eventually (gt_mem_nhds (lt_mul_left (hg.π_pos x) hc1))
    · exact (hM.contP x x' θ hθ).eventually (gt_mem_nhds (lt_mul_left (hM.P_pos θ hθ x x') hc1))
    · exact (hM.conte x a θ hθ).eventually (gt_mem_nhds (lt_mul_left (hg.e_pos x a) hc1))
  obtain ⟨u, hu, hθu, hsub⟩ := mem_nhdsWithin.1 hev
  refine ⟨u, hu.mem_nhds hθu, ?_⟩
  filter_upwards [hBC] with ω hω
  filter_upwards [hω, hdet] with n hn hn2 θ' hθ'u hθ'
  obtain ⟨hπc, hPc, hec⟩ := hsub ⟨hθ'u, hθ'⟩
  have hg' := good_of_mem hM hθ'
  have hpert : likelihood (M.toHMM θ') ω n ≤ c ^ (2 * n + 2) * likelihood (M.toHMM θ) ω n :=
    likelihood_le (by linarith) hg.π_nonneg (fun x y => (hM.P_pos θ hθ x y).le) hg.e_nonneg
      (fun x y => (hM.P_pos θ' hθ' x y).le) hg'.e_nonneg (fun x => (hπc x).le)
      (fun x y => (hPc x y).le) (fun x y => (hec x y).le) ω n
  have hlt : likelihood (M.toHMM θ) ω n < ν ^ (2 * n) * likelihood (M.toHMM θstar) ω n := by
    simpa [hB] using hn
  have hpos : 0 < likelihood (M.toHMM θstar) ω n :=
    likelihood_pos hgs.π_pos (hM.P_pos θstar hθs) hgs.e_pos ω n
  calc likelihood (M.toHMM θ') ω n ≤ c ^ (2 * n + 2) * likelihood (M.toHMM θ) ω n := hpert
    _ ≤ c ^ (2 * n + 2) * (ν ^ (2 * n) * likelihood (M.toHMM θstar) ω n) :=
      mul_le_mul_of_nonneg_left hlt.le (by positivity)
    _ = (c ^ (2 * n + 2) * ν ^ (2 * n)) * likelihood (M.toHMM θstar) ω n := by ring
    _ < 1 * likelihood (M.toHMM θstar) ω n := mul_lt_mul_of_pos_right hn2 hpos
    _ = likelihood (M.toHMM θstar) ω n := one_mul _

end Proof

/-- **Consistency up to equivalence** (Baum and Petrie 1966): for a regular finite hidden Markov
family (nonempty compact `Θ`; continuous `P_θ`, `e_θ`, `π_θ` on `Θ`; positive transition and
emission probabilities; `π_θ` a stationary probability vector), a true parameter `θ* ∈ Θ`, its
stationary observation law `Q` (a probability measure) and any maximum likelihood estimator
`θhat`, almost surely the distance from `θhat n` to the set of parameters in `Θ` equivalent to
`θ*` tends to `0`.

Source: Baum and Petrie (1966); Douc, Moulines and Rydén (2004), Theorem 1. -/
public theorem tendsto_infDist_equivClass {p r K : ℕ} (M : HMMFamily p r K)
    (hM : M.Regular) (θstar : EuclideanSpace ℝ (Fin p)) (hθ : θstar ∈ M.Θ)
    (Q : Measure (ℕ → Fin K)) [IsProbabilityMeasure Q] (hQ : M.IsObsLaw θstar Q)
    (θhat : ℕ → (ℕ → Fin K) → EuclideanSpace ℝ (Fin p)) (hθhat : M.IsMLE θhat) :
    ∀ᵐ ω ∂Q, Tendsto (fun n => Metric.infDist (θhat n ω) {θ ∈ M.Θ | M.Equiv θ θstar}) atTop
      (𝓝 0)
    := by
  classical
  rcases isEmpty_or_nonempty (ℕ → Fin K) with hE | ⟨⟨ω0⟩⟩
  · exact Filter.Eventually.of_forall fun ω => isEmptyElim ω
  have hgs := good_of_mem hM hθ
  have := hgs.nonempty
  set E := {θ ∈ M.Θ | M.Equiv θ θstar} with hE
  have key : ∀ ε > 0, ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, Metric.infDist (θhat n ω) E < ε := by
    intro ε hε
    set Kε := M.Θ ∩ {θ | ε ≤ Metric.infDist θ E}
    have hK : IsCompact Kε :=
      hM.compact.inter_right (isClosed_le continuous_const (Metric.continuous_infDist_pt _))
    have hloc : ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ∀ θ ∈ Kε, θ ∈ M.Θ →
        likelihood (M.toHMM θ) ω n < likelihood (M.toHMM θstar) ω n := by
      refine hK.induction_on (p := fun S => ∀ᵐ ω ∂Q, ∀ᶠ n in atTop, ∀ θ ∈ S, θ ∈ M.Θ →
        likelihood (M.toHMM θ) ω n < likelihood (M.toHMM θstar) ω n) ?_ ?_ ?_ ?_
      · exact Filter.Eventually.of_forall fun ω => Filter.Eventually.of_forall
          fun n θ hθ' => ((Set.mem_empty_iff_false θ).1 hθ').elim
      · intro s t hst ht
        exact ht.mono fun ω hω => hω.mono fun n hn θ hθ' => hn θ (hst hθ')
      · intro s t hs ht
        exact (hs.and ht).mono fun ω hω => (hω.1.and hω.2).mono fun n hn θ hθ' =>
          hθ'.elim (hn.1 θ) (hn.2 θ)
      · intro θ hθK
        have hne : ¬ M.Equiv θ θstar := fun h => by
          have h0 : Metric.infDist θ E = 0 := Metric.infDist_zero_of_mem ⟨hθK.1, h⟩
          have := hθK.2
          simp only [Set.mem_ofPred_eq] at this
          linarith
        obtain ⟨U, hU, hUp⟩ := local_bound M hM hθ Q hQ ω0 hθK.1 hne
        exact ⟨U, mem_nhdsWithin_of_mem_nhds hU, hUp⟩
    filter_upwards [hloc] with ω hω
    filter_upwards [hω] with n hn
    by_contra hge
    push Not at hge
    have hmem : θhat n ω ∈ Kε := ⟨((hθhat n).2.2 ω).1, hge⟩
    have hlt := hn _ hmem hmem.1
    have hmle := ((hθhat n).2.2 ω).2 θstar hθ
    have hg' := good_of_mem hM hmem.1
    unfold HMMFamily.logLik at hmle
    have hp1 : 0 < likelihood (M.toHMM θstar) ω n :=
      likelihood_pos hgs.π_pos (hM.P_pos θstar hθ) hgs.e_pos ω n
    have hp2 : 0 < likelihood (M.toHMM (θhat n ω)) ω n :=
      likelihood_pos hg'.π_pos (hM.P_pos _ hmem.1) hg'.e_pos ω n
    rw [Real.log_le_log_iff hp1 hp2] at hmle
    linarith
  have hall : ∀ᵐ ω ∂Q, ∀ k : ℕ, ∀ᶠ n in atTop,
      Metric.infDist (θhat n ω) E < 1 / ((k : ℝ) + 1) :=
    ae_all_iff.2 fun k => key _ (by positivity)
  filter_upwards [hall] with ω hω
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt hε
  obtain ⟨N, hN⟩ := Filter.eventually_atTop.1 (hω k)
  refine ⟨N, fun n hn => ?_⟩
  rw [Real.dist_eq, sub_zero, abs_of_nonneg Metric.infDist_nonneg]
  exact (hN n hn).trans hk

end WantedExt.Biology.ComputationalBiology.HiddenMarkovMLEConsistencyWanted
