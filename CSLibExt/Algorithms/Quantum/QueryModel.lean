/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Algorithms.Quantum.Grover.Basic
public import CSLibExt.Algorithms.Quantum.QueryOracle
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Data.ENat.Lattice
public import Mathlib.LinearAlgebra.UnitaryGroup

/-!
# The quantum query model

A `T`-query algorithm on a finite register `R` applies input-independent unitaries
`U 0, U 1, …, U T` with a call to an oracle between consecutive ones, starting from a basis
state, and measures in the computational basis (`QueryAlgorithm`, `QueryAlgorithm.finalAmplitudes`,
`QueryAlgorithm.outputProb`). For a Boolean input `x : ι → Bool` the register of the bit oracle
and the controlled phase oracle is `(ι × Bool) × W`: a query index `i`, an answer bit `b` and a
workspace `w`.

* The **bit oracle** `bitOracle x` maps `|(i, b), w⟩` to `|(i, b ⊕ xᵢ), w⟩`
  (`bitOracle_mulVec_single`); on `Fin n` it acts on basis labels as `Cslib.Quantum.queryOracle`
  (`bitOracle_mulVec_single_eq_queryOracle`).
* The **controlled phase oracle** `controlledPhaseOracle x` multiplies `|(i, b), w⟩` by
  `(-1)^(b xᵢ)`. Conjugating the answer bit by a Hadamard gate converts the two oracles into each
  other (`answerHadamard_mul_bitOracle_mul_answerHadamard`,
  `answerHadamard_mul_controlledPhaseOracle_mul_answerHadamard`), so each kind of algorithm is
  simulated by the other with the same number of queries
  (`exists_bitOracle_of_controlledPhaseOracle`, `exists_controlledPhaseOracle_of_bitOracle`).
* The **uncontrolled phase oracle** `uncontrolledPhaseOracle x` multiplies `|i, w⟩` on the
  register `ι × W` by `(-1)^xᵢ`. One bit query whose answer bit holds `|0⟩ - |1⟩` implements it
  (`bitOracle_mulVec_minus`), so every uncontrolled phase algorithm is simulated by a bit
  algorithm with the same number of queries (`exists_bitOracle_of_uncontrolledPhaseOracle`). The
  converse fails: the oracles of `x` and of its complement differ by a global sign
  (`uncontrolledPhaseOracle_not`), so no uncontrolled phase algorithm tells them apart
  (`outputProb_uncontrolledPhaseOracle_not`), while one bit query reads any `xᵢ`
  (`exists_outputProb_bitOracle_eq_one`). The real-amplitude phase oracle of Grover search,
  `Cslib.Grover.phaseOracle`, is the uncontrolled phase oracle of the marked set restricted to
  real amplitudes (`uncontrolledPhaseOracle_mulVec_ofReal`); it supplies no controlled access.
* **Value queries.** For `x : ι → Fin m`, the value oracle `valueOracle k x` XORs the `k`-bit
  binary encoding `binaryEnc k (x i)` (injective when `m ≤ 2 ^ k`, `binaryEnc_injective`) into a
  `k`-bit answer register; it is its own inverse (`valueOracle_mul_self`). One value query counts
  as one query (`valueQueryComplexity`); no phase conversion is claimed for it.

`queryComplexity D f ε`, the bounded-error query complexity `Q_ε(f)` of `f` on the promise domain
`D`, is the least number of bit-oracle queries of an algorithm that outputs `f x` with
probability at least `1 - ε` on every `x ∈ D` (`⊤` when there is none). It is the selected oracle
resource: upper bounds transfer to it from controlled and uncontrolled phase algorithms
(`queryComplexity_le_of_controlledPhaseOracle`, `queryComplexity_le_of_uncontrolledPhaseOracle`)
and lower bounds from controlled phase algorithms (`le_queryComplexity_of_controlledPhaseOracle`);
no transfer of lower bounds from uncontrolled phase algorithms is claimed. Algorithms compose
(`queryState_appendSteps`), for a unitary oracle, output probabilities sum to `1`
(`QueryAlgorithm.outputProb_true_add_false`), and a `0`-query algorithm has output probabilities
independent of the oracle (`QueryAlgorithm.outputProb_eq_of_zero`).

## Sources

* R. de Wolf, *Quantum Computing: Lecture Notes*, arXiv:1907.09415v6, Section 2.4 (the query
  `|i, b⟩ ↦ |i, b ⊕ xᵢ⟩` and its phase version through an answer bit in `|0⟩ - |1⟩`),
  Exercise 2.10 (controlled versus uncontrolled phase queries) and Chapter 11.1 (`T`-query
  algorithms and the query complexities `Q_ε`).
-/

@[expose] public section

namespace Cslib.QueryModel

set_option autoImplicit false

open Matrix

/-! ## Query algorithms -/

section Algorithms

variable {R : Type*} [Fintype R] [DecidableEq R]

/-- **State after `t` queries.** For matrices `U 0, U 1, …` and an oracle `O` on a finite
register `R` and an initial vector `ψ₀`, `queryState U O ψ₀ 0 = U 0 ψ₀` and
`queryState U O ψ₀ (t + 1) = U (t + 1) (O (queryState U O ψ₀ t))`: the state after the unitary
that follows the `t`-th query. -/
noncomputable def queryState (U : ℕ → Matrix R R ℂ) (O : Matrix R R ℂ) (ψ₀ : R → ℂ) :
    ℕ → R → ℂ
  | 0 => U 0 *ᵥ ψ₀
  | t + 1 => U (t + 1) *ᵥ (O *ᵥ queryState U O ψ₀ t)

/-- **Query algorithm.** A `T`-query algorithm on the finite register `R` applies the unitaries
`U 0, U 1, …, U T` (the values `U t` for `t > T` are not used) with a call to the oracle between
consecutive ones, starting from the basis state `init`, and then measures in the computational
basis; it outputs `out r` when it observes the basis state `r`. -/
structure QueryAlgorithm (R : Type*) [Fintype R] [DecidableEq R] (T : ℕ) where
  /-- The input-independent unitary applied after `t` queries. -/
  U : ℕ → Matrix.unitaryGroup R ℂ
  /-- The initial basis state. -/
  init : R
  /-- The output read from the measured basis state. -/
  out : R → Bool

/-! ### Private: norms and signs along a run -/

private theorem sum_norm_mulVec_sq {U : Matrix R R ℂ} (hU : U ∈ Matrix.unitaryGroup R ℂ)
    (v : R → ℂ) : ∑ r, ‖(U *ᵥ v) r‖ ^ 2 = ∑ r, ‖v r‖ ^ 2 := by
  have hU' : star U * U = 1 := Matrix.mem_unitaryGroup_iff'.mp hU
  have hscalar : ∀ z : ℂ, ((‖z‖ ^ 2 : ℝ) : ℂ) = star z * z := by
    intro z
    rw [Complex.sq_norm, Complex.normSq_eq_conj_mul_self, starRingEnd_apply]
  have hsum : ∀ w : R → ℂ, ((∑ r, ‖w r‖ ^ 2 : ℝ) : ℂ) = star w ⬝ᵥ w := by
    intro w
    simp only [Complex.ofReal_sum, hscalar, dotProduct, Pi.star_apply]
  have hmain : star (U *ᵥ v) ⬝ᵥ (U *ᵥ v) = star v ⬝ᵥ v := by
    rw [Matrix.star_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_vecMul,
      ← Matrix.star_eq_conjTranspose, hU', Matrix.vecMul_one]
  apply Complex.ofReal_inj.mp
  rw [hsum (U *ᵥ v), hsum v]
  exact hmain

private theorem sum_norm_queryState_sq (U : ℕ → Matrix.unitaryGroup R ℂ) {O : Matrix R R ℂ}
    (hO : O ∈ Matrix.unitaryGroup R ℂ) (ψ₀ : R → ℂ) (t : ℕ) :
    ∑ r, ‖queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ t r‖ ^ 2 = ∑ r, ‖ψ₀ r‖ ^ 2 := by
  induction t with
  | zero => exact sum_norm_mulVec_sq (U 0).2 ψ₀
  | succ t ih =>
    change ∑ r, ‖(((U (t + 1) : Matrix R R ℂ) *ᵥ
        (O *ᵥ queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ t)) r)‖ ^ 2 = ∑ r, ‖ψ₀ r‖ ^ 2
    rw [sum_norm_mulVec_sq (U (t + 1)).2, sum_norm_mulVec_sq hO]
    exact ih

omit [DecidableEq R] in
private theorem queryState_neg (U : ℕ → Matrix R R ℂ) (O : Matrix R R ℂ) (ψ₀ : R → ℂ)
    (t : ℕ) : queryState U (-O) ψ₀ t = (-1 : ℂ) ^ t • queryState U O ψ₀ t := by
  induction t with
  | zero =>
    change U 0 *ᵥ ψ₀ = (-1 : ℂ) ^ 0 • (U 0 *ᵥ ψ₀)
    simp only [pow_zero, one_smul]
  | succ t ih =>
    change U (t + 1) *ᵥ ((-O) *ᵥ queryState U (-O) ψ₀ t)
      = (-1 : ℂ) ^ (t + 1) • (U (t + 1) *ᵥ (O *ᵥ queryState U O ψ₀ t))
    rw [ih, Matrix.mulVec_smul, Matrix.mulVec_smul, Matrix.neg_mulVec, Matrix.mulVec_neg,
      pow_succ, mul_smul, neg_one_smul]

namespace QueryAlgorithm

variable {T : ℕ}

/-- **Final state** of a `T`-query algorithm run with the oracle `O`:
`U T O U (T - 1) ⋯ O U 0 |init⟩`. -/
noncomputable def finalAmplitudes (A : QueryAlgorithm R T) (O : Matrix R R ℂ) : R → ℂ :=
  queryState (fun t => (A.U t : Matrix R R ℂ)) O (Pi.single A.init 1) T

/-- **Output probability.** The Born weight of the outcome `b` for a `T`-query algorithm run
with the oracle `O`: the sum of `‖ψ r‖ ^ 2` over the basis states `r` with `out r = b`, where
`ψ` is the final state. When `O` is unitary this is the probability of outputting `b` (Born
rule for the computational basis), and the two values then sum to `1`. -/
noncomputable def outputProb (A : QueryAlgorithm R T) (O : Matrix R R ℂ) (b : Bool) : ℝ :=
  ∑ r ∈ Finset.univ.filter (fun r => A.out r = b), ‖A.finalAmplitudes O r‖ ^ 2

/-- **Bounded-error computation.** A query algorithm computes `f` on the promise domain `D`
with error at most `ε`, run with the oracle `O x` on the input `x`, when the Born weight of the
outcome `f x` is at least `1 - ε` for every `x ∈ D`, i.e. `1 - ε ≤ outputProb (O x) (f x)`: the
probability of outputting `f x` when `O x` is unitary. -/
def ComputesWithin {X : Type*} (A : QueryAlgorithm R T) (O : X → Matrix R R ℂ) (D : Set X)
    (f : X → Bool) (ε : ℝ) : Prop :=
  ∀ x ∈ D, 1 - ε ≤ A.outputProb (O x) (f x)

/-- Output probabilities are nonnegative. -/
theorem outputProb_nonneg (A : QueryAlgorithm R T) (O : Matrix R R ℂ) (b : Bool) :
    0 ≤ A.outputProb O b := by
  unfold outputProb
  apply Finset.sum_nonneg
  intro r _
  exact sq_nonneg _

/-- **Unit norm.** Run with a unitary oracle, the final state of a query algorithm has squared
norm `1`. -/
theorem sum_norm_finalAmplitudes_sq (A : QueryAlgorithm R T) {O : Matrix R R ℂ}
    (hO : O ∈ Matrix.unitaryGroup R ℂ) : ∑ r, ‖A.finalAmplitudes O r‖ ^ 2 = 1 := by
  simp only [finalAmplitudes]
  rw [sum_norm_queryState_sq _ hO]
  rw [Finset.sum_eq_single A.init]
  · rw [Pi.single_eq_same, norm_one, one_pow]
  · intro b _ hb
    rw [Pi.single_eq_of_ne hb, norm_zero]
    exact zero_pow two_ne_zero
  · intro h
    exact absurd (Finset.mem_univ A.init) h

/-- Run with a unitary oracle, the two output probabilities of a query algorithm sum to `1`. -/
theorem outputProb_true_add_false (A : QueryAlgorithm R T) {O : Matrix R R ℂ}
    (hO : O ∈ Matrix.unitaryGroup R ℂ) : A.outputProb O true + A.outputProb O false = 1 := by
  have hfilter : Finset.univ.filter (fun r => A.out r = false)
      = Finset.univ.filter (fun r => ¬A.out r = true) := by
    apply Finset.filter_congr
    intro r _
    exact Bool.eq_false_iff
  simp only [outputProb]
  rw [hfilter, Finset.sum_filter_add_sum_filter_not]
  exact sum_norm_finalAmplitudes_sq A hO

/-- **Nonvacuity.** The final state of a `0`-query algorithm does not depend on the oracle. -/
theorem finalAmplitudes_eq_of_zero (A : QueryAlgorithm R 0) (O O' : Matrix R R ℂ) :
    A.finalAmplitudes O = A.finalAmplitudes O' := by
  simp only [finalAmplitudes, queryState]

/-- **Nonvacuity.** The output probabilities of a `0`-query algorithm do not depend on the
oracle, so they are the same for every input. -/
theorem outputProb_eq_of_zero (A : QueryAlgorithm R 0) (O O' : Matrix R R ℂ) (b : Bool) :
    A.outputProb O b = A.outputProb O' b := by
  simp only [outputProb]
  rw [finalAmplitudes_eq_of_zero A O O']

end QueryAlgorithm

/-- **Composed step sequence.** Running the steps `U` for `T₁` queries and then the steps `V`:
`U 0, …, U (T₁ - 1)`, then `V 0 * U T₁`, then `V 1, V 2, …`. -/
noncomputable def appendSteps (U V : ℕ → Matrix.unitaryGroup R ℂ) (T₁ : ℕ) :
    ℕ → Matrix.unitaryGroup R ℂ :=
  fun t => if t < T₁ then U t else if t = T₁ then V 0 * U T₁ else V (t - T₁)

private theorem queryState_appendSteps_of_lt (U V : ℕ → Matrix.unitaryGroup R ℂ)
    (O : Matrix R R ℂ) (ψ₀ : R → ℂ) {T₁ t : ℕ} (ht : t < T₁) :
    queryState (fun t => (appendSteps U V T₁ t : Matrix R R ℂ)) O ψ₀ t =
      queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ t := by
  revert ht
  induction t with
  | zero =>
    intro ht
    have h0 : (appendSteps U V T₁ 0 : Matrix R R ℂ) = (U 0 : Matrix R R ℂ) := by
      unfold appendSteps
      rw [ite_eq_left ht]
    simp only [queryState, h0]
  | succ t ih =>
    intro ht
    have ht' : t < T₁ := by omega
    have hstep : (appendSteps U V T₁ (t + 1) : Matrix R R ℂ) =
        (U (t + 1) : Matrix R R ℂ) := by
      unfold appendSteps
      rw [ite_eq_left ht]
    simp only [queryState, ih ht', hstep]

private theorem queryState_appendSteps_self (U V : ℕ → Matrix.unitaryGroup R ℂ)
    (O : Matrix R R ℂ) (ψ₀ : R → ℂ) (T₁ : ℕ) :
    queryState (fun t => (appendSteps U V T₁ t : Matrix R R ℂ)) O ψ₀ T₁ =
      (V 0 : Matrix R R ℂ) *ᵥ queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ T₁ := by
  cases T₁ with
  | zero =>
    have hstep : (appendSteps U V 0 0 : Matrix R R ℂ) =
        ((V 0 * U 0 : Matrix.unitaryGroup R ℂ) : Matrix R R ℂ) := by
      unfold appendSteps
      split_ifs <;> (first | rfl | omega)
    simp only [queryState, hstep, Matrix.UnitaryGroup.mul_val, Matrix.mulVec_mulVec]
  | succ T₁ =>
    have hinner :
        queryState (fun t => (appendSteps U V (T₁ + 1) t : Matrix R R ℂ)) O ψ₀ T₁ =
          queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ T₁ :=
      queryState_appendSteps_of_lt U V O ψ₀ (by omega : T₁ < T₁ + 1)
    have hstep : (appendSteps U V (T₁ + 1) (T₁ + 1) : Matrix R R ℂ) =
        ((V 0 * U (T₁ + 1) : Matrix.unitaryGroup R ℂ) : Matrix R R ℂ) := by
      unfold appendSteps
      split_ifs <;> (first | rfl | omega)
    simp only [queryState, hinner, hstep, Matrix.UnitaryGroup.mul_val,
      Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Composition.** After `T₁ + s` queries, the composed steps reach the state that `s` queries
of the steps `V` reach from the state after `T₁` queries of the steps `U`. -/
theorem queryState_appendSteps (U V : ℕ → Matrix.unitaryGroup R ℂ) (O : Matrix R R ℂ)
    (ψ₀ : R → ℂ) (T₁ s : ℕ) :
    queryState (fun t => (appendSteps U V T₁ t : Matrix R R ℂ)) O ψ₀ (T₁ + s) =
      queryState (fun t => (V t : Matrix R R ℂ)) O
        (queryState (fun t => (U t : Matrix R R ℂ)) O ψ₀ T₁) s := by
  induction s with
  | zero =>
    simpa only [Nat.add_zero, queryState] using
      queryState_appendSteps_self U V O ψ₀ T₁
  | succ s ih =>
    have hassoc : T₁ + (s + 1) = (T₁ + s) + 1 := by omega
    have hsub : (T₁ + s) + 1 - T₁ = s + 1 := by omega
    have hstep : (appendSteps U V T₁ ((T₁ + s) + 1) : Matrix R R ℂ) =
        (V (s + 1) : Matrix R R ℂ) := by
      unfold appendSteps
      split_ifs <;> (first | omega | rw [hsub])
    rw [hassoc]
    simp only [queryState, ih, hstep]

/-- **Composition of algorithms.** Continuing a `T₁`-query algorithm with the steps `V` for `T₂`
more queries gives a `(T₁ + T₂)`-query algorithm whose final state is that of `V` started from
the final state of the first algorithm. -/
theorem QueryAlgorithm.finalAmplitudes_appendSteps {T₁ : ℕ} (A : QueryAlgorithm R T₁)
    (V : ℕ → Matrix.unitaryGroup R ℂ) (T₂ : ℕ) (out : R → Bool) (O : Matrix R R ℂ) :
    (⟨appendSteps A.U V T₁, A.init, out⟩ : QueryAlgorithm R (T₁ + T₂)).finalAmplitudes O =
      queryState (fun t => (V t : Matrix R R ℂ)) O (A.finalAmplitudes O) T₂ := by
  unfold QueryAlgorithm.finalAmplitudes
  exact queryState_appendSteps A.U V O _ T₁ T₂

end Algorithms

/-! ## Oracles -/

section Oracles

variable {ι W : Type*} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]

/-- **Bit oracle.** For `x : ι → Bool`, the matrix on the register `(ι × Bool) × W` (query
index, answer bit, workspace) that maps `|(i, b), w⟩` to `|(i, b ⊕ xᵢ), w⟩`. -/
noncomputable def bitOracle (x : ι → Bool) : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ :=
  Matrix.of fun r s => if r = ((s.1.1, xor s.1.2 (x s.1.1)), s.2) then 1 else 0

/-- **Controlled phase oracle.** For `x : ι → Bool`, the diagonal matrix on `(ι × Bool) × W`
that multiplies `|(i, b), w⟩` by `(-1)^(b xᵢ)`. -/
noncomputable def controlledPhaseOracle (x : ι → Bool) :
    Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ :=
  Matrix.diagonal fun r => if r.1.2 && x r.1.1 then -1 else 1

/-- **Uncontrolled phase oracle.** For `x : ι → Bool`, the diagonal matrix on the register
`ι × W` (query index, workspace) that multiplies `|i, w⟩` by `(-1)^xᵢ`. -/
noncomputable def uncontrolledPhaseOracle (x : ι → Bool) : Matrix (ι × W) (ι × W) ℂ :=
  Matrix.diagonal fun r => if x r.1 then -1 else 1

/-- **Hadamard gate on the answer bit.** The matrix on `(ι × Bool) × W` that acts as
`H = (1/√2) [[1, 1], [1, -1]]` on the answer bit and as the identity on the query index and the
workspace. -/
noncomputable def answerHadamard : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ :=
  Matrix.of fun r s =>
    if r.1.1 = s.1.1 ∧ r.2 = s.2 then
      ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if r.1.2 && s.1.2 then -1 else 1)
    else 0

/-- **Binary encoding.** The `k` low-order binary digits of `v : Fin m`, least significant
first: digit `j` is `v.val.testBit j`. -/
def binaryEnc (k : ℕ) {m : ℕ} (v : Fin m) : Fin k → Bool :=
  fun j => v.val.testBit j.val

/-- **Value oracle.** For `x : ι → Fin m`, the matrix on `(ι × (Fin k → Bool)) × W` that maps
`|(i, b), w⟩` to `|(i, b ⊕ enc(xᵢ)), w⟩`, where `enc = binaryEnc k` and `⊕` is the bitwise
exclusive or of `k`-bit strings. -/
noncomputable def valueOracle {m : ℕ} (k : ℕ) (x : ι → Fin m) :
    Matrix ((ι × (Fin k → Bool)) × W) ((ι × (Fin k → Bool)) × W) ℂ :=
  Matrix.of fun r s =>
    if r = ((s.1.1, fun j => xor (s.1.2 j) (binaryEnc k (x s.1.1) j)), s.2) then 1 else 0

/-! ### Private: matrices acting on the answer bit only -/

/-- The matrix that acts on the answer bit by `M i` when the query index is `i`, and as the
identity on the query index and the workspace. -/
private noncomputable def answerBlock (M : ι → Matrix Bool Bool ℂ) :
    Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ :=
  Matrix.of fun r s => if r.1.1 = s.1.1 ∧ r.2 = s.2 then M r.1.1 r.1.2 s.1.2 else 0

/-- The Hadamard matrix on one bit. -/
private noncomputable def hadamardBool : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if a && b then -1 else 1)

/-- The matrix of `a ↦ a ⊕ c` on one bit. -/
private noncomputable def flipBool (c : Bool) : Matrix Bool Bool ℂ :=
  Matrix.of fun a b => if a = xor b c then 1 else 0

/-- The diagonal matrix with entry `-1` at `a = 1` when `c = 1`. -/
private noncomputable def phaseBool (c : Bool) : Matrix Bool Bool ℂ :=
  Matrix.diagonal fun a => if a && c then -1 else 1

private theorem answerBlock_mul (M N : ι → Matrix Bool Bool ℂ) :
    answerBlock (W := W) M * answerBlock N = answerBlock fun i => M i * N i := by
  ext r c
  simp only [answerBlock, Matrix.mul_apply, Matrix.of_apply]
  by_cases h1 : r.1.1 = c.1.1
  · by_cases h2 : r.2 = c.2
    · have h : r.1.1 = c.1.1 ∧ r.2 = c.2 := ⟨h1, h2⟩
      rw [ite_eq_left h]
      simp only [Fintype.sum_prod_type]
      have h_outer : ∀ x : ι, x ≠ r.1.1 →
          (∑ b : Bool, ∑ w : W,
            (if r.1.1 = x ∧ r.2 = w then M r.1.1 r.1.2 b else 0) *
            (if x = c.1.1 ∧ w = c.2 then N x b c.1.2 else 0)) = 0 := by
        intro x hx
        apply Fintype.sum_eq_zero
        intro b
        apply Fintype.sum_eq_zero
        intro w
        have hneg : ¬ (r.1.1 = x ∧ r.2 = w) := fun h => hx h.1.symm
        rw [ite_eq_right hneg, zero_mul]
      rw [Fintype.sum_eq_single r.1.1 h_outer]
      have h_inner : ∀ b : Bool,
          (∑ w : W,
            (if r.1.1 = r.1.1 ∧ r.2 = w then M r.1.1 r.1.2 b else 0) *
            (if r.1.1 = c.1.1 ∧ w = c.2 then N r.1.1 b c.1.2 else 0)) =
          M r.1.1 r.1.2 b * N r.1.1 b c.1.2 := by
        intro b
        have hw : ∀ w : W, w ≠ r.2 →
            ((if r.1.1 = r.1.1 ∧ r.2 = w then M r.1.1 r.1.2 b else 0) *
            (if r.1.1 = c.1.1 ∧ w = c.2 then N r.1.1 b c.1.2 else 0)) = 0 := by
          intro w hww
          have hneg : ¬ (r.1.1 = r.1.1 ∧ r.2 = w) := fun h => hww h.2.symm
          rw [ite_eq_right hneg, zero_mul]
        rw [Fintype.sum_eq_single r.2 hw]
        have hr : r.1.1 = r.1.1 ∧ r.2 = r.2 := ⟨rfl, rfl⟩
        have hc : r.1.1 = c.1.1 ∧ r.2 = c.2 := ⟨h1, h2⟩
        rw [ite_eq_left hr, ite_eq_left hc]
      calc (∑ b : Bool, ∑ w : W,
          (if r.1.1 = r.1.1 ∧ r.2 = w then M r.1.1 r.1.2 b else 0) *
          (if r.1.1 = c.1.1 ∧ w = c.2 then N r.1.1 b c.1.2 else 0))
          = ∑ b : Bool, M r.1.1 r.1.2 b * N r.1.1 b c.1.2 :=
            Finset.sum_congr rfl (fun b _ => h_inner b)
        _ = (M r.1.1 * N r.1.1) r.1.2 c.1.2 := by
            simp only [Matrix.mul_apply]
    · have hrc : ¬ (r.1.1 = c.1.1 ∧ r.2 = c.2) := fun h => h2 h.2
      simp only [ite_eq_right hrc]
      apply Fintype.sum_eq_zero
      intro m
      by_cases hr : r.2 = m.2
      · by_cases hm : m.2 = c.2
        · have : r.2 = c.2 := hr.trans hm
          contradiction
        · have hmc : ¬ (m.1.1 = c.1.1 ∧ m.2 = c.2) := fun h => hm h.2
          simp only [ite_eq_right hmc, mul_zero]
      · have hrm : ¬ (r.1.1 = m.1.1 ∧ r.2 = m.2) := fun h => hr h.2
        simp only [ite_eq_right hrm, zero_mul]
  · have hrc : ¬ (r.1.1 = c.1.1 ∧ r.2 = c.2) := fun h => h1 h.1
    simp only [ite_eq_right hrc]
    apply Fintype.sum_eq_zero
    intro m
    by_cases hr : r.1.1 = m.1.1
    · by_cases hm : m.1.1 = c.1.1
      · have : r.1.1 = c.1.1 := hr.trans hm
        contradiction
      · have hmc : ¬ (m.1.1 = c.1.1 ∧ m.2 = c.2) := fun h => hm h.1
        simp only [ite_eq_right hmc, mul_zero]
    · have hrm : ¬ (r.1.1 = m.1.1 ∧ r.2 = m.2) := fun h => hr h.1
      simp only [ite_eq_right hrm, zero_mul]

omit [Fintype ι] [Fintype W] in
private theorem conjTranspose_answerBlock (M : ι → Matrix Bool Bool ℂ) :
    (answerBlock (W := W) M)ᴴ = answerBlock fun i => (M i)ᴴ := by
  ext r c
  simp only [answerBlock, Matrix.conjTranspose_apply, Matrix.of_apply]
  by_cases h : r.1.1 = c.1.1 ∧ r.2 = c.2
  · have hsymm : c.1.1 = r.1.1 ∧ c.2 = r.2 := ⟨h.1.symm, h.2.symm⟩
    simp only [ite_eq_left hsymm, ite_eq_left h]
    rw [hsymm.1]
  · have hsymm : ¬ (c.1.1 = r.1.1 ∧ c.2 = r.2) := by
      intro hc
      apply h
      exact ⟨hc.1.symm, hc.2.symm⟩
    simp only [ite_eq_right hsymm, ite_eq_right h]
    exact star_zero _

omit [Fintype ι] [Fintype W] in
private theorem answerBlock_one : answerBlock (ι := ι) (W := W) (fun _ => 1) = 1 := by
  ext r c
  obtain ⟨⟨i1, b1⟩, w1⟩ := r
  obtain ⟨⟨i2, b2⟩, w2⟩ := c
  simp only [answerBlock, Matrix.one_apply]
  by_cases h1 : i1 = i2 <;> by_cases h2 : w1 = w2 <;> by_cases h3 : b1 = b2 <;>
    simp [h1, h2, h3]

private theorem answerBlock_mem_unitaryGroup {M : ι → Matrix Bool Bool ℂ}
    (hM : ∀ i, M i ∈ Matrix.unitaryGroup Bool ℂ) :
    answerBlock (W := W) M ∈ Matrix.unitaryGroup ((ι × Bool) × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star (answerBlock (W := W) M) =
      answerBlock fun i => star (M i) :=
    conjTranspose_answerBlock (W := W) M
  rw [hstar, answerBlock_mul]
  have hpoint : (fun i => star (M i) * M i) = (fun _ => (1 : Matrix Bool Bool ℂ)) := by
    funext i
    exact Matrix.mem_unitaryGroup_iff'.mp (hM i)
  rw [hpoint, answerBlock_one]

private theorem inv_sqrt_two_mul_self :
    ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ = 1 / 2 := by
  have h : Real.sqrt 2 * Real.sqrt 2 = (2 : ℝ) :=
    Real.mul_self_sqrt (by norm_num)
  have h2 : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = (2 : ℝ)⁻¹ := by
    rw [← mul_inv, h]
  have hc : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ =
      (((Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ : ℝ) : ℂ) := by
    simp only [← Complex.ofReal_inv, ← Complex.ofReal_mul]
  rw [hc, h2]
  simp only [Complex.ofReal_inv]
  norm_num

private theorem hadamardBool_mul_self : hadamardBool * hadamardBool = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardBool, Matrix.one_apply]
  cases a <;> cases b <;> simp <;> linear_combination 2 * inv_sqrt_two_mul_self

private theorem hadamardBool_mem_unitaryGroup : hadamardBool ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star hadamardBool = hadamardBool := by
    ext a b
    simp only [Matrix.star_apply, hadamardBool]
    cases a <;> cases b <;> simp
  rw [hstar, hadamardBool_mul_self]

private theorem flipBool_mul_self (c : Bool) : flipBool c * flipBool c = 1 := by
  ext a b
  simp only [Matrix.mul_apply, Fintype.sum_bool, flipBool, Matrix.one_apply]
  cases a <;> cases b <;> cases c <;> simp

private theorem flipBool_mem_unitaryGroup (c : Bool) : flipBool c ∈ Matrix.unitaryGroup Bool ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  have hstar : star (flipBool c) = flipBool c := by
    ext a b
    simp only [Matrix.star_apply, flipBool]
    cases a <;> cases b <;> cases c <;> simp
  rw [hstar, flipBool_mul_self]

private theorem hadamardBool_mul_flipBool_mul_hadamardBool (c : Bool) :
    hadamardBool * flipBool c * hadamardBool = phaseBool c := by
  ext a b
  cases a <;> cases b <;> cases c <;>
    simp only [Matrix.mul_apply, Fintype.sum_bool, hadamardBool, flipBool,
      phaseBool] <;> simp
  · linear_combination 2 * inv_sqrt_two_mul_self
  · linear_combination 2 * inv_sqrt_two_mul_self
  · linear_combination 2 * inv_sqrt_two_mul_self
  · linear_combination (-2) * inv_sqrt_two_mul_self

omit [Fintype ι] [Fintype W] in
private theorem bitOracle_eq_answerBlock (x : ι → Bool) :
    bitOracle (W := W) x = answerBlock fun i => flipBool (x i) := by
  ext r c
  obtain ⟨⟨i1, b1⟩, w1⟩ := r
  obtain ⟨⟨i2, b2⟩, w2⟩ := c
  simp only [bitOracle, answerBlock, flipBool]
  by_cases h1 : i1 = i2
  · by_cases h2 : w1 = w2
    · cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1, h2]
    · have h2s : ¬ w2 = w1 := fun h => h2 h.symm
      cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1, h2]
  · have h1s : ¬ i2 = i1 := fun h => h1 h.symm
    cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1]

omit [Fintype ι] [Fintype W] in
private theorem controlledPhaseOracle_eq_answerBlock (x : ι → Bool) :
    controlledPhaseOracle (W := W) x = answerBlock fun i => phaseBool (x i) := by
  ext r c
  obtain ⟨⟨i1, b1⟩, w1⟩ := r
  obtain ⟨⟨i2, b2⟩, w2⟩ := c
  simp only [controlledPhaseOracle, answerBlock, phaseBool]
  by_cases h1 : i1 = i2
  · by_cases h2 : w1 = w2
    · cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1, h2]
    · cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1, h2]
  · cases b1 <;> cases b2 <;> cases (x i1) <;> simp [h1]

omit [Fintype ι] [Fintype W] in
private theorem answerHadamard_eq_answerBlock :
    answerHadamard (ι := ι) (W := W) = answerBlock fun _ => hadamardBool := by
  rfl

private theorem bitOracle_mulVec_apply (x : ι → Bool) (v : (ι × Bool) × W → ℂ)
    (r : (ι × Bool) × W) :
    (bitOracle x *ᵥ v) r = v ((r.1.1, xor r.1.2 (x r.1.1)), r.2) := by
  simp only [Matrix.mulVec_apply_eq_sum, bitOracle, Matrix.of_apply]
  have hxor : ∀ a b : Bool, xor (xor a b) b = a := by
    intro a b
    cases a <;> cases b <;> rfl
  have hflip : ∀ c : (ι × Bool) × W,
      (r = ((c.1.1, xor c.1.2 (x c.1.1)), c.2)) ↔
      (c = ((r.1.1, xor r.1.2 (x r.1.1)), r.2)) := by
    intro c
    constructor
    · rintro rfl
      change c = ((c.1.1, xor (xor c.1.2 (x c.1.1)) (x c.1.1)), c.2)
      rw [hxor]
    · rintro rfl
      change r = ((r.1.1, xor (xor r.1.2 (x r.1.1)) (x r.1.1)), r.2)
      rw [hxor]
  simp only [hflip]
  have h_single : ∀ c : (ι × Bool) × W,
      c ≠ ((r.1.1, xor r.1.2 (x r.1.1)), r.2) →
      ((if c = ((r.1.1, xor r.1.2 (x r.1.1)), r.2) then (1 : ℂ) else 0) * v c) = 0 := by
    intro c hc
    rw [ite_eq_right hc, zero_mul]
  rw [Fintype.sum_eq_single _ h_single]
  have hself : ((r.1.1, xor r.1.2 (x r.1.1)), r.2) =
      ((r.1.1, xor r.1.2 (x r.1.1)), r.2) := rfl
  rw [ite_eq_left hself, one_mul]

private theorem valueOracle_mulVec_apply {m : ℕ} (k : ℕ) (x : ι → Fin m)
    (v : (ι × (Fin k → Bool)) × W → ℂ) (r : (ι × (Fin k → Bool)) × W) :
    (valueOracle k x *ᵥ v) r =
      v ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2) := by
  simp only [Matrix.mulVec_apply_eq_sum, valueOracle, Matrix.of_apply]
  have hxor : ∀ a b : Bool, xor (xor a b) b = a := by
    intro a b
    cases a <;> cases b <;> rfl
  have hflip : ∀ c : (ι × (Fin k → Bool)) × W,
      (r = ((c.1.1, fun j => xor (c.1.2 j) (binaryEnc k (x c.1.1) j)), c.2)) ↔
      (c = ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2)) := by
    intro c
    constructor
    · rintro rfl
      change c = ((c.1.1,
        fun j => xor (xor (c.1.2 j) (binaryEnc k (x c.1.1) j))
          (binaryEnc k (x c.1.1) j)), c.2)
      simp only [hxor]
    · rintro rfl
      change r = ((r.1.1,
        fun j => xor (xor (r.1.2 j) (binaryEnc k (x r.1.1) j))
          (binaryEnc k (x r.1.1) j)), r.2)
      simp only [hxor]
  simp only [hflip]
  have h_single : ∀ c : (ι × (Fin k → Bool)) × W,
      c ≠ ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2) →
      ((if c = ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2)
        then (1 : ℂ) else 0) * v c) = 0 := by
    intro c hc
    rw [ite_eq_right hc, zero_mul]
  rw [Fintype.sum_eq_single _ h_single]
  have hself : ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2) =
      ((r.1.1, fun j => xor (r.1.2 j) (binaryEnc k (x r.1.1) j)), r.2) := rfl
  rw [ite_eq_left hself, one_mul]

omit [Fintype ι] [Fintype W] in
private theorem conjTranspose_valueOracle {m : ℕ} (k : ℕ) (x : ι → Fin m) :
    (valueOracle (W := W) k x)ᴴ = valueOracle k x := by
  ext r c
  obtain ⟨⟨i1, b1⟩, w1⟩ := r
  obtain ⟨⟨i2, b2⟩, w2⟩ := c
  simp only [valueOracle, Matrix.conjTranspose_apply]
  have h_inv : ∀ a e : Bool, xor (xor a e) e = a := by
    intro a e
    cases a <;> cases e <;> rfl
  have h_forward :
      ((i1, b1), w1) = ((i2, fun j => xor (b2 j) (binaryEnc k (x i2) j)), w2) →
      ((i2, b2), w2) = ((i1, fun j => xor (b1 j) (binaryEnc k (x i1) j)), w1) := by
    intro h
    have hi : i1 = i2 := by
      have h1 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.1.1) h
      simpa using h1
    have hw : w1 = w2 := by
      have h2 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.2) h
      simpa using h2
    have hb : b1 = fun j => xor (b2 j) (binaryEnc k (x i2) j) := by
      have h3 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.1.2) h
      simpa using h3
    have hb2 : b2 = fun j => xor (b1 j) (binaryEnc k (x i1) j) := by
      funext j
      have hbj : b1 j = xor (b2 j) (binaryEnc k (x i2) j) := congrFun hb j
      have hej : binaryEnc k (x i1) j = binaryEnc k (x i2) j := by rw [hi]
      have hcalc : xor (b1 j) (binaryEnc k (x i1) j) = b2 j := by
        rw [hbj, hej, h_inv]
      exact hcalc.symm
    rw [hi.symm, hw.symm, hb2]
  have h_backward :
      ((i2, b2), w2) = ((i1, fun j => xor (b1 j) (binaryEnc k (x i1) j)), w1) →
      ((i1, b1), w1) = ((i2, fun j => xor (b2 j) (binaryEnc k (x i2) j)), w2) := by
    intro h
    have hi : i2 = i1 := by
      have h1 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.1.1) h
      simpa using h1
    have hw : w2 = w1 := by
      have h2 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.2) h
      simpa using h2
    have hb : b2 = fun j => xor (b1 j) (binaryEnc k (x i1) j) := by
      have h3 := congrArg (fun p : (ι × (Fin k → Bool)) × W => p.1.2) h
      simpa using h3
    have hb1 : b1 = fun j => xor (b2 j) (binaryEnc k (x i2) j) := by
      funext j
      have hbj : b2 j = xor (b1 j) (binaryEnc k (x i1) j) := congrFun hb j
      have hej : binaryEnc k (x i2) j = binaryEnc k (x i1) j := by rw [hi]
      have hcalc : xor (b2 j) (binaryEnc k (x i2) j) = b1 j := by
        rw [hbj, hej, h_inv]
      exact hcalc.symm
    rw [hi.symm, hw.symm, hb1]
  by_cases hP : ((i1, b1), w1) =
      ((i2, fun j => xor (b2 j) (binaryEnc k (x i2) j)), w2)
  · have hQ : ((i2, b2), w2) =
        ((i1, fun j => xor (b1 j) (binaryEnc k (x i1) j)), w1) :=
      h_forward hP
    rw [Matrix.of_apply, Matrix.of_apply, apply_ite star, star_one, star_zero,
      ite_eq_left hP, ite_eq_left hQ]
  · have hQ : ¬ ((i2, b2), w2) =
        ((i1, fun j => xor (b1 j) (binaryEnc k (x i1) j)), w1) := by
      intro hq
      apply hP
      exact h_backward hq
    rw [Matrix.of_apply, Matrix.of_apply, apply_ite star, star_one, star_zero,
      ite_eq_right hP, ite_eq_right hQ]

/-! ### Oracle facts -/

/-- The bit oracle maps the basis state `|(i, b), w⟩` to `|(i, b ⊕ xᵢ), w⟩`. -/
theorem bitOracle_mulVec_single (x : ι → Bool) (i : ι) (b : Bool) (w : W) :
    bitOracle x *ᵥ Pi.single ((i, b), w) 1 = Pi.single ((i, xor b (x i)), w) 1 := by
  funext r
  obtain ⟨⟨i', b'⟩, w'⟩ := r
  simp only [bitOracle_mulVec_apply, Pi.single_apply]
  have hx : ∀ (a b c : Bool), (xor a c = b) ↔ (a = xor b c) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  have hiff : ((((i', xor b' (x i')), w') = ((i, b), w)) ↔
      (((i', b'), w') = ((i, xor b (x i)), w))) := by
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨h1, ?_⟩, h3⟩
      have hxc : x i' = x i := by rw [h1]
      rw [hxc] at h2
      exact (hx _ _ _).mp h2
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨h1, ?_⟩, h3⟩
      have hxc : x i' = x i := by rw [h1]
      rw [hxc]
      exact (hx _ _ _).mpr h2
  simp only [hiff]

/-- On `Fin n`, the bit oracle acts on basis states as the basis-level query oracle
`Cslib.Quantum.queryOracle`, with the workspace unchanged. -/
theorem bitOracle_mulVec_single_eq_queryOracle {n : ℕ} (x : Fin n → Bool) (p : Fin n × Bool)
    (w : W) :
    bitOracle x *ᵥ Pi.single (p, w) 1 = Pi.single (Cslib.Quantum.queryOracle x p, w) 1 := by
  obtain ⟨i, b⟩ := p
  rw [bitOracle_mulVec_single, Cslib.Quantum.queryOracle_apply]

/-- The bit oracle is its own inverse. -/
theorem bitOracle_mul_self (x : ι → Bool) : bitOracle (W := W) x * bitOracle x = 1 := by
  rw [bitOracle_eq_answerBlock, answerBlock_mul]
  have h : (fun i => flipBool (x i) * flipBool (x i)) = fun _ => 1 :=
    funext fun i => flipBool_mul_self (x i)
  rw [h, answerBlock_one]

/-- The bit oracle is unitary. -/
theorem bitOracle_mem_unitaryGroup (x : ι → Bool) :
    bitOracle (W := W) x ∈ Matrix.unitaryGroup ((ι × Bool) × W) ℂ := by
  rw [bitOracle_eq_answerBlock]
  exact answerBlock_mem_unitaryGroup fun i => flipBool_mem_unitaryGroup (x i)

/-- The controlled phase oracle is unitary. -/
theorem controlledPhaseOracle_mem_unitaryGroup (x : ι → Bool) :
    controlledPhaseOracle (W := W) x ∈ Matrix.unitaryGroup ((ι × Bool) × W) ℂ := by
  have hphase : ∀ c : Bool, phaseBool c ∈ Matrix.unitaryGroup Bool ℂ := by
    intro c
    have hH := hadamardBool_mem_unitaryGroup
    have hF := flipBool_mem_unitaryGroup c
    have h1 : hadamardBool * flipBool c ∈ Matrix.unitaryGroup Bool ℂ :=
      mul_mem hH hF
    have h2 : hadamardBool * flipBool c * hadamardBool ∈ Matrix.unitaryGroup Bool ℂ :=
      mul_mem h1 hH
    rw [hadamardBool_mul_flipBool_mul_hadamardBool] at h2
    exact h2
  rw [controlledPhaseOracle_eq_answerBlock]
  exact answerBlock_mem_unitaryGroup fun i => hphase (x i)

/-- The uncontrolled phase oracle is unitary. -/
theorem uncontrolledPhaseOracle_mem_unitaryGroup (x : ι → Bool) :
    uncontrolledPhaseOracle (W := W) x ∈ Matrix.unitaryGroup (ι × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff']
  simp only [uncontrolledPhaseOracle, star_eq_conjTranspose,
    diagonal_conjTranspose, diagonal_mul_diagonal, Pi.star_apply]
  have h : (fun r : ι × W => star (if x r.1 then (-1 : ℂ) else 1) *
      (if x r.1 then (-1 : ℂ) else 1)) = fun _ => 1 := by
    funext r
    cases x r.1 <;> simp
  rw [h, diagonal_one]

/-- The Hadamard gate on the answer bit is its own inverse. -/
theorem answerHadamard_mul_self :
    answerHadamard (ι := ι) (W := W) * answerHadamard = 1 := by
  rw [answerHadamard_eq_answerBlock, answerBlock_mul]
  have h : (fun _ : ι => hadamardBool * hadamardBool) = fun _ => 1 :=
    funext fun _ => hadamardBool_mul_self
  rw [h, answerBlock_one]

/-- The Hadamard gate on the answer bit is unitary. -/
theorem answerHadamard_mem_unitaryGroup :
    answerHadamard (ι := ι) (W := W) ∈ Matrix.unitaryGroup ((ι × Bool) × W) ℂ := by
  rw [answerHadamard_eq_answerBlock]
  exact answerBlock_mem_unitaryGroup fun _ => hadamardBool_mem_unitaryGroup

/-- The binary encoding on `k` digits is injective on `Fin m` when `m ≤ 2 ^ k`. -/
theorem binaryEnc_injective {k m : ℕ} (h : m ≤ 2 ^ k) :
    Function.Injective (binaryEnc k (m := m)) := by
  intro u v huv
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < k
  · have heq := congrFun huv (⟨i, hi⟩ : Fin k)
    simp only [binaryEnc] at heq
    exact heq
  · have hle : k ≤ i := not_lt.mp hi
    have hpow : 2 ^ k ≤ 2 ^ i := Nat.pow_le_pow_right (by norm_num) hle
    have hu : u.val < 2 ^ i := lt_of_lt_of_le (lt_of_lt_of_le u.isLt h) hpow
    have hv : v.val < 2 ^ i := lt_of_lt_of_le (lt_of_lt_of_le v.isLt h) hpow
    rw [Nat.testBit_lt_two_pow hu, Nat.testBit_lt_two_pow hv]

/-- The value oracle maps `|(i, b), w⟩` to `|(i, b ⊕ enc(xᵢ)), w⟩`. -/
theorem valueOracle_mulVec_single {m : ℕ} (k : ℕ) (x : ι → Fin m) (i : ι) (b : Fin k → Bool)
    (w : W) :
    valueOracle k x *ᵥ Pi.single ((i, b), w) 1 =
      Pi.single ((i, fun j => xor (b j) (binaryEnc k (x i) j)), w) 1 := by
  funext r
  obtain ⟨⟨i', b'⟩, w'⟩ := r
  simp only [valueOracle_mulVec_apply, Pi.single_apply]
  have hx : ∀ (a b c : Bool), (xor a c = b) ↔ (a = xor b c) := by
    intro a b c
    cases a <;> cases b <;> cases c <;> decide
  have hiff : ((((i', fun j => xor (b' j) (binaryEnc k (x i') j)), w') = ((i, b), w)) ↔
      (((i', b'), w') = ((i, fun j => xor (b j) (binaryEnc k (x i) j)), w))) := by
    simp only [Prod.mk.injEq]
    constructor
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨h1, ?_⟩, h3⟩
      funext j
      have h2j := congrFun h2 j
      have hxc : binaryEnc k (x i') j = binaryEnc k (x i) j := by rw [h1]
      rw [hxc] at h2j
      exact (hx _ _ _).mp h2j
    · intro h
      obtain ⟨⟨h1, h2⟩, h3⟩ := h
      refine ⟨⟨h1, ?_⟩, h3⟩
      funext j
      have h2j := congrFun h2 j
      have hxc : binaryEnc k (x i') j = binaryEnc k (x i) j := by rw [h1]
      rw [hxc]
      exact (hx _ _ _).mpr h2j
  simp only [hiff]

/-- The value oracle is its own inverse (the exclusive or is reversible). -/
theorem valueOracle_mul_self {m : ℕ} (k : ℕ) (x : ι → Fin m) :
    valueOracle (W := W) k x * valueOracle k x = 1 := by
  apply Matrix.ext_of_mulVec_single
  intro r
  obtain ⟨⟨i, b⟩, w⟩ := r
  rw [← Matrix.mulVec_mulVec, valueOracle_mulVec_single,
    valueOracle_mulVec_single, Matrix.one_mulVec]
  have hgen : ∀ a e : Bool, xor (xor a e) e = a := by
    intro a e
    cases a <;> cases e <;> rfl
  have hflip : (fun j => xor (xor (b j) (binaryEnc k (x i) j))
      (binaryEnc k (x i) j)) = b := funext fun j => hgen _ _
  rw [hflip]

/-- The value oracle is unitary. -/
theorem valueOracle_mem_unitaryGroup {m : ℕ} (k : ℕ) (x : ι → Fin m) :
    valueOracle (W := W) k x ∈ Matrix.unitaryGroup ((ι × (Fin k → Bool)) × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', star_eq_conjTranspose,
    conjTranspose_valueOracle]
  exact valueOracle_mul_self k x

/-! ## Conversions between oracles -/

/-- **Bit to controlled phase.** Conjugating the answer bit of the bit oracle by a Hadamard gate
gives the controlled phase oracle. -/
theorem answerHadamard_mul_bitOracle_mul_answerHadamard (x : ι → Bool) :
    answerHadamard * bitOracle (W := W) x * answerHadamard = controlledPhaseOracle x := by
  rw [answerHadamard_eq_answerBlock, bitOracle_eq_answerBlock,
    answerBlock_mul, answerBlock_mul,
    controlledPhaseOracle_eq_answerBlock]
  have h : (fun i => hadamardBool * flipBool (x i) * hadamardBool) =
      fun i => phaseBool (x i) :=
    funext fun i => hadamardBool_mul_flipBool_mul_hadamardBool (x i)
  rw [h]

/-- **Controlled phase to bit.** Conjugating the answer bit of the controlled phase oracle by a
Hadamard gate gives the bit oracle. -/
theorem answerHadamard_mul_controlledPhaseOracle_mul_answerHadamard (x : ι → Bool) :
    answerHadamard * controlledPhaseOracle (W := W) x * answerHadamard = bitOracle x := by
  have hrev : ∀ c : Bool, hadamardBool * phaseBool c * hadamardBool = flipBool c := by
    intro c
    rw [← hadamardBool_mul_flipBool_mul_hadamardBool]
    have hassoc : hadamardBool * (hadamardBool * flipBool c * hadamardBool) *
        hadamardBool =
        (hadamardBool * hadamardBool) * flipBool c *
          (hadamardBool * hadamardBool) := by
      simp only [mul_assoc]
    rw [hassoc, hadamardBool_mul_self, one_mul, mul_one]
  rw [answerHadamard_eq_answerBlock, controlledPhaseOracle_eq_answerBlock,
    answerBlock_mul, answerBlock_mul, bitOracle_eq_answerBlock]
  have h : (fun i => hadamardBool * phaseBool (x i) * hadamardBool) =
      fun i => flipBool (x i) :=
    funext fun i => hrev (x i)
  rw [h]

/-- **Phase kickback.** On a vector whose answer bit is in the state `|0⟩ - |1⟩`, the bit oracle
acts as the uncontrolled phase oracle on the query index and the workspace. -/
theorem bitOracle_mulVec_minus (x : ι → Bool) (φ : ι × W → ℂ) :
    bitOracle x *ᵥ (fun r => (if r.1.2 then -1 else 1) * φ (r.1.1, r.2)) =
      fun r => (if r.1.2 then -1 else 1) * (uncontrolledPhaseOracle x *ᵥ φ) (r.1.1, r.2) := by
  funext r
  obtain ⟨⟨i, b⟩, w⟩ := r
  simp only [bitOracle_mulVec_apply]
  have hU : (uncontrolledPhaseOracle x *ᵥ φ) (i, w) =
      (if x i then (-1 : ℂ) else 1) * φ (i, w) := by
    simp only [uncontrolledPhaseOracle, Matrix.mulVec_diagonal]
  rw [hU]
  cases b <;> cases x i <;> simp

omit [Fintype ι] [Fintype W] in
/-- **Complement.** The uncontrolled phase oracles of `x` and of its complement differ by a
global sign. -/
theorem uncontrolledPhaseOracle_not (x : ι → Bool) :
    uncontrolledPhaseOracle (W := W) (fun i => !x i) = -uncontrolledPhaseOracle x := by
  simp only [uncontrolledPhaseOracle, Matrix.diagonal_neg]
  congr 1
  funext r
  have hb : ∀ b : Bool, (if !b then (-1 : ℂ) else 1) =
      -(if b then (-1 : ℂ) else 1) := by
    intro b
    cases b <;> simp
  exact hb (x r.1)

/-- **Grover interface.** On real amplitude vectors, the uncontrolled phase oracle of the
indicator of a marked set, with a trivial workspace, is the phase oracle of Grover search. -/
theorem uncontrolledPhaseOracle_mulVec_ofReal {α : Type*} [Fintype α] [DecidableEq α]
    (marked : Finset α) (ψ : Cslib.Grover.Amplitude α) :
    uncontrolledPhaseOracle (W := Unit) (fun a => decide (a ∈ marked)) *ᵥ
        (fun r => ((ψ r.1 : ℝ) : ℂ)) =
      fun r => ((Cslib.Grover.phaseOracle marked ψ r.1 : ℝ) : ℂ) := by
  funext r
  obtain ⟨a, _⟩ := r
  simp only [uncontrolledPhaseOracle, Matrix.mulVec_diagonal,
    Cslib.Grover.phaseOracle]
  by_cases ha : a ∈ marked <;> simp [ha, Complex.ofReal_neg]

/-! ### Private: the constructions behind the simulations -/

/-- Steps conjugated by the answer Hadamard: `H U 0`, `H U t H` for `0 < t < T`, `U T H`
(and `U 0` when `T = 0`). -/
private noncomputable def conjSteps (U : ℕ → Matrix.unitaryGroup ((ι × Bool) × W) ℂ)
    (T : ℕ) : ℕ → Matrix.unitaryGroup ((ι × Bool) × W) ℂ :=
  fun t =>
    (if t < T then ⟨answerHadamard, answerHadamard_mem_unitaryGroup⟩ else 1) * U t *
      (if 0 < t then ⟨answerHadamard, answerHadamard_mem_unitaryGroup⟩ else 1)

private theorem queryState_conjSteps (U : ℕ → Matrix.unitaryGroup ((ι × Bool) × W) ℂ)
    (T : ℕ) {O O' : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ}
    (hO : answerHadamard * O * answerHadamard = O') (ψ₀ : (ι × Bool) × W → ℂ) {t : ℕ}
    (ht : t ≤ T) :
    queryState (fun t => (conjSteps U T t : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ)) O
        ψ₀ t =
      (if t < T then answerHadamard else 1) *ᵥ
        queryState (fun t => (U t : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ)) O' ψ₀ t := by
  have hO' : answerHadamard * (O * answerHadamard) = O' := by
    rw [← mul_assoc, hO]
  induction t with
  | zero =>
    simp only [queryState, conjSteps, lt_self_iff_false, ite_false,
      Matrix.UnitaryGroup.mul_val]
    split_ifs with hT
    · simp only [Matrix.UnitaryGroup.one_val, mul_one, Matrix.mulVec_mulVec]
    · simp only [Matrix.UnitaryGroup.one_val, mul_one, Matrix.mulVec_mulVec]
  | succ t ih =>
    have htT : t < T := by omega
    have h0 : 0 < t + 1 := by omega
    have hle : t ≤ T := by omega
    simp only [queryState]
    rw [ih hle]
    simp only [conjSteps, ite_eq_left h0, ite_eq_left htT,
      Matrix.UnitaryGroup.mul_val]
    split_ifs with hT
    · simp only [Matrix.mulVec_mulVec, mul_assoc, hO']
    · simp only [Matrix.UnitaryGroup.one_val, Matrix.mulVec_mulVec, mul_assoc,
        hO']

/-- `U` on the query index and the workspace, the identity on the answer bit. -/
private noncomputable def liftAnswer (U : Matrix (ι × W) (ι × W) ℂ) :
    Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ :=
  Matrix.of fun r s => if r.1.2 = s.1.2 then U (r.1.1, r.2) (s.1.1, s.2) else 0

omit [DecidableEq ι] [DecidableEq W] in
private theorem liftAnswer_mul (U V : Matrix (ι × W) (ι × W) ℂ) :
    liftAnswer U * liftAnswer V = liftAnswer (U * V) := by
  have hterm : ∀ (x y : Bool) (a b : ℂ),
      (if x = y then a else 0) * (if y = x then b else 0) =
        if x = y then a * b else 0 := by
    intro x y a b
    by_cases hxy : x = y
    · simp only [ite_eq_left hxy, ite_eq_left hxy.symm]
    · simp only [ite_eq_right hxy, zero_mul]
  rw [← Matrix.ext_iff]
  intro r s
  by_cases h : r.1.2 = s.1.2
  · simp only [liftAnswer, Matrix.of_apply, Matrix.mul_apply, ite_eq_left h]
    rw [← h]
    simp only [hterm, Fintype.sum_prod_type]
    conv =>
      lhs
      arg 2
      intro j
      rw [Finset.sum_comm]
    simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  · simp only [liftAnswer, Matrix.of_apply, Matrix.mul_apply, ite_eq_right h]
    refine Finset.sum_eq_zero (fun q _ => ?_)
    by_cases hq : r.1.2 = q.1.2
    · simp only [ite_eq_left hq, ite_eq_right (fun h2 => h (hq.trans h2)), mul_zero]
    · simp only [ite_eq_right hq, zero_mul]

omit [Fintype ι] [Fintype W] [DecidableEq ι] [DecidableEq W] in
private theorem liftAnswer_star (U : Matrix (ι × W) (ι × W) ℂ) :
    star (liftAnswer U) = liftAnswer (star U) := by
  rw [← Matrix.ext_iff]
  intro r s
  simp only [Matrix.star_apply, liftAnswer, Matrix.of_apply]
  by_cases h : s.1.2 = r.1.2
  · simp only [ite_eq_left h, ite_eq_left h.symm]
  · simp only [ite_eq_right h, ite_eq_right (Ne.symm h), star_zero]

private theorem liftAnswer_mem_unitaryGroup {U : Matrix (ι × W) (ι × W) ℂ}
    (hU : U ∈ Matrix.unitaryGroup (ι × W) ℂ) :
    liftAnswer U ∈ Matrix.unitaryGroup ((ι × Bool) × W) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', liftAnswer_star, liftAnswer_mul,
    Matrix.mem_unitaryGroup_iff'.mp hU]
  rw [← Matrix.ext_iff]
  intro r s
  obtain ⟨⟨i, c⟩, w⟩ := r
  obtain ⟨⟨j, d⟩, v⟩ := s
  simp only [liftAnswer, Matrix.of_apply, Matrix.one_apply]
  by_cases h : ((i, c), w) = ((j, d), v)
  · have hc : c = d := congrArg (fun r : (ι × Bool) × W => r.1.2) h
    have hiw : (i, w) = (j, v) := congrArg (fun r : (ι × Bool) × W => (r.1.1, r.2)) h
    simp only [ite_eq_left h, ite_eq_left hc, ite_eq_left hiw]
  · simp only [ite_eq_right h]
    by_cases h1 : c = d
    · by_cases h2 : (i, w) = (j, v)
      · have hij : i = j := congrArg Prod.fst h2
        have hwv : w = v := congrArg Prod.snd h2
        simp only [ite_eq_left h1, ite_eq_left h2]
        exact absurd (by rw [hij, h1, hwv]) h
      · simp only [ite_eq_left h1, ite_eq_right h2]
    · simp only [ite_eq_right h1]

/-- The vector `φ` with the answer bit in the state `(|0⟩ - |1⟩) / √2`. -/
private noncomputable def minusAncilla (φ : ι × W → ℂ) : (ι × Bool) × W → ℂ :=
  fun r => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * (if r.1.2 then -1 else 1) * φ (r.1.1, r.2)

omit [DecidableEq ι] [DecidableEq W] in
private theorem liftAnswer_mulVec_minusAncilla (U : Matrix (ι × W) (ι × W) ℂ)
    (φ : ι × W → ℂ) : liftAnswer U *ᵥ minusAncilla φ = minusAncilla (U *ᵥ φ) := by
  funext r
  simp only [Matrix.mulVec_apply_eq_sum, liftAnswer, Matrix.of_apply, minusAncilla,
    ite_mul, zero_mul, Fintype.sum_prod_type]
  conv =>
    lhs
    arg 2
    intro j
    rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  apply Finset.sum_congr rfl
  intro v _
  ring

private theorem bitOracle_mulVec_minusAncilla (x : ι → Bool) (φ : ι × W → ℂ) :
    bitOracle x *ᵥ minusAncilla φ = minusAncilla (uncontrolledPhaseOracle x *ᵥ φ) := by
  have hscale : ∀ ψ : ι × W → ℂ, minusAncilla ψ = ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ •
      (fun r => (if r.1.2 then -1 else 1) * ψ (r.1.1, r.2)) := by
    intro ψ
    funext r
    simp only [minusAncilla, Pi.smul_apply, smul_eq_mul, mul_assoc]
  rw [hscale φ, hscale (uncontrolledPhaseOracle x *ᵥ φ), Matrix.mulVec_smul,
    bitOracle_mulVec_minus]

private theorem answerHadamard_mulVec_single_true (i : ι) (w : W) :
    answerHadamard *ᵥ Pi.single ((i, true), w) 1 = minusAncilla (Pi.single (i, w) 1) := by
  rw [Matrix.mulVec_single_one]
  funext r
  obtain ⟨⟨j, c⟩, v⟩ := r
  simp only [Matrix.col_apply, answerHadamard_eq_answerBlock, answerBlock,
    Matrix.of_apply, hadamardBool, minusAncilla, Pi.single_apply]
  by_cases h : (j, v) = (i, w)
  · have hji : j = i := congrArg Prod.fst h
    have hwv : v = w := congrArg Prod.snd h
    have han : j = i ∧ v = w := ⟨hji, hwv⟩
    simp only [ite_eq_left han, ite_eq_left h, mul_one, Bool.and_true]
  · have hne : ¬(j = i ∧ v = w) := fun h2 => h (by rw [h2.1, h2.2])
    simp only [ite_eq_right hne, ite_eq_right h, mul_zero]

/-- The bit-oracle steps simulating the uncontrolled phase steps `U`: `liftAnswer (U 0) H`, then
`liftAnswer (U t)`. -/
private noncomputable def ancillaSteps (U : ℕ → Matrix.unitaryGroup (ι × W) ℂ) :
    ℕ → Matrix.unitaryGroup ((ι × Bool) × W) ℂ :=
  fun t =>
    if t = 0 then
      ⟨liftAnswer (U 0), liftAnswer_mem_unitaryGroup (U 0).2⟩ *
        ⟨answerHadamard, answerHadamard_mem_unitaryGroup⟩
    else ⟨liftAnswer (U t), liftAnswer_mem_unitaryGroup (U t).2⟩

private theorem queryState_ancillaSteps (U : ℕ → Matrix.unitaryGroup (ι × W) ℂ)
    (x : ι → Bool) (i₀ : ι) (w₀ : W) (t : ℕ) :
    queryState (fun t => (ancillaSteps U t : Matrix ((ι × Bool) × W) ((ι × Bool) × W) ℂ))
        (bitOracle x) (Pi.single ((i₀, true), w₀) 1) t =
      minusAncilla
        (queryState (fun t => (U t : Matrix (ι × W) (ι × W) ℂ)) (uncontrolledPhaseOracle x)
          (Pi.single (i₀, w₀) 1) t) := by
  induction t with
  | zero =>
    simp only [queryState, ancillaSteps, ite_true, Matrix.UnitaryGroup.mul_val,
      ← Matrix.mulVec_mulVec, answerHadamard_mulVec_single_true,
      liftAnswer_mulVec_minusAncilla]
  | succ t ih =>
    have hne : ¬ (t + 1 = 0) := by omega
    simp only [queryState]
    rw [ih]
    simp only [ancillaSteps, ite_eq_right hne, bitOracle_mulVec_minusAncilla,
      liftAnswer_mulVec_minusAncilla]

omit [DecidableEq ι] [DecidableEq W] in
private theorem sum_filter_norm_minusAncilla_sq (out : ι × W → Bool) (b : Bool)
    (φ : ι × W → ℂ) :
    ∑ r ∈ Finset.univ.filter (fun r : (ι × Bool) × W => out (r.1.1, r.2) = b),
        ‖minusAncilla φ r‖ ^ 2 =
      ∑ s ∈ Finset.univ.filter (fun s => out s = b), ‖φ s‖ ^ 2 := by
  have hsqrt : ‖((Real.sqrt 2 : ℝ) : ℂ)⁻¹‖ ^ 2 = 1 / 2 := by
    rw [norm_inv, Complex.norm_real, Real.norm_eq_abs,
      abs_of_nonneg (Real.sqrt_nonneg 2), inv_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  simp only [Finset.sum_filter, Fintype.sum_prod_type]
  conv =>
    lhs
    arg 2
    intro i
    rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  by_cases h : out (i, w) = b
  · simp only [ite_eq_left h, Fintype.sum_bool, minusAncilla,
      ite_true, Bool.false_eq_true, ite_false, norm_mul, mul_pow, norm_neg, norm_one,
      one_pow, hsqrt]
    ring
  · simp only [ite_eq_right h, Finset.sum_const_zero]

/-! ## Simulations between oracle kinds -/

/-- **Controlled phase queries from bit queries.** Every `T`-query algorithm with the controlled
phase oracle has a `T`-query counterpart with the bit oracle, with the same output map and the
same final state on every input. -/
theorem exists_bitOracle_of_controlledPhaseOracle {T : ℕ}
    (A : QueryAlgorithm ((ι × Bool) × W) T) :
    ∃ A' : QueryAlgorithm ((ι × Bool) × W) T, A'.out = A.out ∧
      ∀ x, A'.finalAmplitudes (bitOracle x) = A.finalAmplitudes (controlledPhaseOracle x) := by
  refine ⟨{ U := conjSteps A.U T, init := A.init, out := A.out }, rfl, fun x => ?_⟩
  unfold QueryAlgorithm.finalAmplitudes
  have h := queryState_conjSteps A.U T
    (O := bitOracle x) (O' := controlledPhaseOracle x)
    (answerHadamard_mul_bitOracle_mul_answerHadamard x)
    (Pi.single A.init 1) (t := T) (le_refl T)
  simp only [ite_eq_right (lt_irrefl T), Matrix.one_mulVec] at h
  exact h

/-- **Bit queries from controlled phase queries.** Every `T`-query algorithm with the bit oracle
has a `T`-query counterpart with the controlled phase oracle, with the same output map and the
same final state on every input. -/
theorem exists_controlledPhaseOracle_of_bitOracle {T : ℕ}
    (A : QueryAlgorithm ((ι × Bool) × W) T) :
    ∃ A' : QueryAlgorithm ((ι × Bool) × W) T, A'.out = A.out ∧
      ∀ x, A'.finalAmplitudes (controlledPhaseOracle x) = A.finalAmplitudes (bitOracle x) := by
  refine ⟨{ U := conjSteps A.U T, init := A.init, out := A.out }, rfl, fun x => ?_⟩
  unfold QueryAlgorithm.finalAmplitudes
  have h := queryState_conjSteps A.U T
    (O := controlledPhaseOracle x) (O' := bitOracle x)
    (answerHadamard_mul_controlledPhaseOracle_mul_answerHadamard x)
    (Pi.single A.init 1) (t := T) (le_refl T)
  simp only [ite_eq_right (lt_irrefl T), Matrix.one_mulVec] at h
  exact h

/-- **Uncontrolled phase queries from bit queries.** Every `T`-query algorithm with the
uncontrolled phase oracle on `ι × W` has a `T`-query counterpart with the bit oracle on
`(ι × Bool) × W`, with the same output probabilities on every input. -/
theorem exists_bitOracle_of_uncontrolledPhaseOracle {T : ℕ} (A : QueryAlgorithm (ι × W) T) :
    ∃ A' : QueryAlgorithm ((ι × Bool) × W) T,
      ∀ x b, A'.outputProb (bitOracle x) b = A.outputProb (uncontrolledPhaseOracle x) b := by
  let A' : QueryAlgorithm ((ι × Bool) × W) T :=
    { U := ancillaSteps A.U, init := ((A.init.1, true), A.init.2),
      out := fun r => A.out (r.1.1, r.2) }
  refine ⟨A', fun x b => ?_⟩
  have hFinal : A'.finalAmplitudes (bitOracle x) =
      minusAncilla (A.finalAmplitudes (uncontrolledPhaseOracle x)) :=
    queryState_ancillaSteps A.U x A.init.1 A.init.2 T
  unfold QueryAlgorithm.outputProb
  rw [hFinal]
  exact sum_filter_norm_minusAncilla_sq A.out b (A.finalAmplitudes (uncontrolledPhaseOracle x))

/-- **Boundary: uncontrolled access.** No algorithm with the uncontrolled phase oracle tells an
input from its complement: its output probabilities on `x` and on `fun i => !x i` agree. -/
theorem outputProb_uncontrolledPhaseOracle_not {T : ℕ} (A : QueryAlgorithm (ι × W) T)
    (x : ι → Bool) (b : Bool) :
    A.outputProb (uncontrolledPhaseOracle fun i => !x i) b =
      A.outputProb (uncontrolledPhaseOracle x) b := by
  rw [uncontrolledPhaseOracle_not]
  unfold QueryAlgorithm.outputProb QueryAlgorithm.finalAmplitudes
  have hPow : ‖(-1 : ℂ) ^ T‖ = 1 := by
    simp only [norm_pow, norm_neg, norm_one, one_pow]
  apply Finset.sum_congr rfl
  intro r _
  simp only [queryState_neg, Pi.smul_apply, norm_smul, hPow, one_mul]

/-- **Boundary: bit access.** One bit query reads the bit `xᵢ` with certainty. -/
theorem exists_outputProb_bitOracle_eq_one (i : ι) :
    ∃ A : QueryAlgorithm ((ι × Bool) × Unit) 1, ∀ x, A.outputProb (bitOracle x) (x i) = 1 := by
  refine ⟨{ U := fun _ => 1, init := ((i, false), ()), out := fun r => r.1.2 },
    fun x => ?_⟩
  have hFinal : ({ U := fun _ => 1, init := ((i, false), ()), out := fun r => r.1.2 } :
      QueryAlgorithm ((ι × Bool) × Unit) 1).finalAmplitudes (bitOracle x) =
      Pi.single ((i, x i), ()) 1 := by
    unfold QueryAlgorithm.finalAmplitudes
    simp only [queryState, OneMemClass.coe_one, Matrix.one_mulVec,
      bitOracle_mulVec_single, Bool.false_xor]
  unfold QueryAlgorithm.outputProb
  rw [hFinal]
  change ∑ r ∈ Finset.univ.filter (fun r : (ι × Bool) × Unit => r.1.2 = x i),
    ‖Pi.single ((i, x i), ()) 1 r‖ ^ 2 = 1
  have hMem : ((i, x i), ()) ∈ Finset.univ.filter
      (fun r : (ι × Bool) × Unit => r.1.2 = x i) := by
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  have h0 : ∀ b ∈ Finset.univ.filter (fun r : (ι × Bool) × Unit => r.1.2 = x i),
      b ≠ ((i, x i), ()) →
      ‖Pi.single (M := fun _ => ℂ) ((i, x i), ()) 1 b‖ ^ 2 = 0 := by
    intro b _ hne
    have hS : Pi.single (M := fun _ => ℂ) ((i, x i), ()) 1 b = 0 :=
      Pi.single_eq_of_ne hne 1
    simp only [hS, norm_zero, zero_pow two_ne_zero]
  have h1 : ((i, x i), ()) ∉ Finset.univ.filter
      (fun r : (ι × Bool) × Unit => r.1.2 = x i) →
      ‖Pi.single (M := fun _ => ℂ) ((i, x i), ()) 1 ((i, x i), ())‖ ^ 2 = 0 := by
    intro h
    exact absurd hMem h
  have hSum := Finset.sum_eq_single ((i, x i), ()) h0 h1
  simp only [Pi.single_eq_same, norm_one, one_pow] at hSum
  exact hSum

end Oracles

/-! ## Query complexity -/

section Complexity

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Bounded-error query complexity `Q_ε(f)`.** For a promise domain `D` of Boolean inputs and
`f : (ι → Bool) → Bool`, the least `T` such that some `T`-query algorithm with the bit oracle
and a finite workspace computes `f` on `D` with error at most `ε`; `⊤` when there is none.
When `ι` is empty, `(ι × Bool) × W` is empty for every workspace `W`, so no such algorithm
exists and the value is `⊤`, even for a constant function; this is the empty-index boundary
of the register encoding; the usual query-complexity reading takes the index type nonempty. -/
noncomputable def queryComplexity (D : Set (ι → Bool)) (f : (ι → Bool) → Bool) (ε : ℝ) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QueryAlgorithm ((ι × Bool) × W) T), A.ComputesWithin bitOracle D f ε), (T : ℕ∞)

/-- **Bounded-error value query complexity.** For a promise domain `D` of inputs
`x : ι → Fin m` and `f : (ι → Fin m) → Bool`, the least `T` such that some `T`-query algorithm
with the value oracle `valueOracle k` and a finite workspace computes `f` on `D` with error at
most `ε`; `⊤` when there is none.
When `ι` is empty, `(ι × (Fin k → Bool)) × W` is empty for every workspace `W`, so no
such algorithm exists and the value is `⊤`, even for a constant function; this is the
empty-index boundary of the register encoding; the usual query-complexity reading
takes the index type nonempty. -/
noncomputable def valueQueryComplexity {m : ℕ} (k : ℕ) (D : Set (ι → Fin m))
    (f : (ι → Fin m) → Bool) (ε : ℝ) : ℕ∞ :=
  ⨅ (T : ℕ) (_ : ∃ (W : Type) (_ : Fintype W) (_ : DecidableEq W)
      (A : QueryAlgorithm ((ι × (Fin k → Bool)) × W) T),
      A.ComputesWithin (valueOracle k) D f ε), (T : ℕ∞)

variable {D : Set (ι → Bool)} {f : (ι → Bool) → Bool} {ε : ℝ}

/-- **Upper bound.** A `T`-query bit algorithm computing `f` on `D` with error at most `ε` shows
`Q_ε(f) ≤ T`. -/
theorem queryComplexity_le {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlgorithm ((ι × Bool) × W) T) (hA : A.ComputesWithin bitOracle D f ε) :
    queryComplexity D f ε ≤ T := by
  unfold queryComplexity
  exact iInf₂_le T ⟨W, inferInstance, inferInstance, A, hA⟩

/-- **Lower bound.** If every bit algorithm computing `f` on `D` with error at most `ε` makes at
least `L` queries, then `L ≤ Q_ε(f)`. -/
theorem le_queryComplexity {L : ℕ∞}
    (h : ∀ (T : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (A : QueryAlgorithm ((ι × Bool) × W) T), A.ComputesWithin bitOracle D f ε → L ≤ T) :
    L ≤ queryComplexity D f ε := by
  unfold queryComplexity
  refine le_iInf₂ fun T hT => ?_
  obtain ⟨W, hW1, hW2, A, hA⟩ := hT
  exact @h T W hW1 hW2 A hA

/-- **Upper bound from controlled phase queries.** A `T`-query algorithm with the controlled
phase oracle computing `f` on `D` with error at most `ε` shows `Q_ε(f) ≤ T`. -/
theorem queryComplexity_le_of_controlledPhaseOracle {W : Type} [Fintype W] [DecidableEq W]
    {T : ℕ} (A : QueryAlgorithm ((ι × Bool) × W) T)
    (hA : A.ComputesWithin controlledPhaseOracle D f ε) : queryComplexity D f ε ≤ T := by
  obtain ⟨A', hOut, hFinal⟩ := exists_bitOracle_of_controlledPhaseOracle A
  refine queryComplexity_le A' ?_
  intro x hx
  have hEq : A'.outputProb (bitOracle x) (f x)
      = A.outputProb (controlledPhaseOracle x) (f x) := by
    unfold QueryAlgorithm.outputProb
    rw [hOut, hFinal x]
  rw [hEq]
  exact hA x hx

/-- **Upper bound from uncontrolled phase queries.** A `T`-query algorithm with the uncontrolled
phase oracle computing `f` on `D` with error at most `ε` shows `Q_ε(f) ≤ T`. -/
theorem queryComplexity_le_of_uncontrolledPhaseOracle {W : Type} [Fintype W] [DecidableEq W]
    {T : ℕ} (A : QueryAlgorithm (ι × W) T)
    (hA : A.ComputesWithin uncontrolledPhaseOracle D f ε) : queryComplexity D f ε ≤ T := by
  obtain ⟨A', hProb⟩ := exists_bitOracle_of_uncontrolledPhaseOracle A
  refine queryComplexity_le A' ?_
  intro x hx
  rw [hProb x (f x)]
  exact hA x hx

/-- **Lower bound from controlled phase queries.** If every algorithm with the controlled phase
oracle computing `f` on `D` with error at most `ε` makes at least `L` queries, then
`L ≤ Q_ε(f)`. -/
theorem le_queryComplexity_of_controlledPhaseOracle {L : ℕ∞}
    (h : ∀ (T : ℕ) (W : Type) [Fintype W] [DecidableEq W]
      (A : QueryAlgorithm ((ι × Bool) × W) T),
      A.ComputesWithin controlledPhaseOracle D f ε → L ≤ T) :
    L ≤ queryComplexity D f ε := by
  apply le_queryComplexity
  intro T W hW1 hW2 A hA
  obtain ⟨A', hOut, hFinal⟩ := exists_controlledPhaseOracle_of_bitOracle A
  refine h T W A' ?_
  intro x hx
  have hEq : A'.outputProb (controlledPhaseOracle x) (f x)
      = A.outputProb (bitOracle x) (f x) := by
    unfold QueryAlgorithm.outputProb
    rw [hOut, hFinal x]
  rw [hEq]
  exact hA x hx

/-- **Upper bound for value queries.** A `T`-query value algorithm computing `f` on `D` with
error at most `ε` shows that the value query complexity is at most `T`. -/
theorem valueQueryComplexity_le {m k : ℕ} {D : Set (ι → Fin m)} {f : (ι → Fin m) → Bool}
    {W : Type} [Fintype W] [DecidableEq W] {T : ℕ}
    (A : QueryAlgorithm ((ι × (Fin k → Bool)) × W) T)
    (hA : A.ComputesWithin (valueOracle k) D f ε) : valueQueryComplexity k D f ε ≤ T := by
  unfold valueQueryComplexity
  exact iInf₂_le T ⟨W, inferInstance, inferInstance, A, hA⟩

end Complexity

end Cslib.QueryModel

end
