/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.GateAction
public import MathlibExt.QuantumInformation.Finite.QuantumFourierTransformDFT
public import MathlibExt.Quantum.UnitaryErrorBudget

/-!
# Exact circuit for the quantum Fourier transform

Qubit `k` of an `n`-qubit register is bit `k` of the basis index, least significant first
(`qBit`). The Hadamard gates and controlled phases `R_k = diag(1, e^{2πi/2^k})` of
`qftRotationGates n`, followed by the swaps of `qftSwapGates n` that reverse the qubit order,
multiply to the `2^n`-point quantum Fourier transform matrix (`qftCircuitMatrix_qftGates`). The
circuit has at most `n ^ 2` gates (`qftGates_length_le`), each unitary
(`qftGates_wellFormed`, `qftGateMatrix_mem_unitaryGroup`), and its matrix is the chronological
product `circuitProd` of its gate matrices (`qftCircuitMatrix_eq_circuitProd`). A single-qubit
gate uses the agreement convention of `gateMatrix`; a swap is the exact Atlas swap gate. The
product form of the columns of the transform is `qftMatrix_two_pow_apply`.

Source: R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Sections 4.4 and 4.5;
P. W. Shor, Polynomial-time algorithms for prime factorization and discrete logarithms on a
quantum computer, SIAM J. Comput. 26 (1997), 1484-1509, Section 4, equation (4.4).
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

open scoped Matrix BigOperators
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open MathlibExt.Quantum.UnitaryErrorBudget

/-! ## Gates -/

/-- **Single-qubit gate on `n` qubits:** the `2 × 2` matrix `U` acting on qubit `p`. The entry at
`(s, t)` is `U (qBit p s) (qBit p t)` when the basis indices `s` and `t` agree at every qubit
other than `p`, and `0` otherwise, as for `gateMatrix`. When `p ≥ n` it is `U 0 0` times the
identity. -/
noncomputable def singleQubitGate (n p : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.of fun s t =>
    if ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val then
      U (qBit p s.val) (qBit p t.val)
    else 0

/-- **Controlled phase on `n` qubits:** the diagonal matrix with entry `z` at the basis states
whose qubits `c` and `t` both read `1`, and `1` at the other basis states. -/
noncomputable def controlledPhase (n c t : ℕ) (z : ℂ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  Matrix.diagonal fun s => if qBit c s.val = 1 ∧ qBit t s.val = 1 then z else 1

/-- **Controlled `R_k` on `n` qubits:** the phase gate `R_k = diag(1, e^{2πi/2^k})` on the target
qubit `t`, controlled by qubit `c`; it multiplies the basis states whose qubits `c` and `t` both
read `1` by `e^{2πi/2^k}`. -/
noncomputable def controlledR (n c t k : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  controlledPhase n c t (Complex.exp (2 * Real.pi * Complex.I / 2 ^ k))

/-- **Gates of the exact quantum Fourier transform circuit.** -/
inductive QFTGate where
  /-- The Hadamard gate on qubit `p`. -/
  | hadamard (p : ℕ)
  /-- The controlled `R_k` with control qubit `c` and target qubit `t`. -/
  | controlledR (c t k : ℕ)
  /-- The swap of qubits `i` and `j`. -/
  | swap (i j : ℕ)
  deriving DecidableEq

/-- **Matrix of a QFT gate on `n` qubits:** `singleQubitGate n p hadamard` for the Hadamard gate
on qubit `p`, `controlledR n c t k` for the controlled `R_k`, and the matrix
`gateMatrix n (i, j, swapEntries)` of the exact Atlas swap gate for the swap of qubits `i` and
`j`. -/
noncomputable def qftGateMatrix (n : ℕ) : QFTGate → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ
  | .hadamard p => singleQubitGate n p hadamard
  | .controlledR c t k => controlledR n c t k
  | .swap i j => gateMatrix n (i, j, swapEntries)

/-- **Well-formed QFT gate on `n` qubits:** a Hadamard gate on a qubit below `n`, a controlled
`R_k` whose control and target are distinct qubits below `n`, or a swap of qubits `i < j < n`. -/
def QFTGateWellFormed (n : ℕ) : QFTGate → Prop
  | .hadamard p => p < n
  | .controlledR c t _ => c < n ∧ t < n ∧ c ≠ t
  | .swap i j => i < j ∧ j < n

/-- **Matrix of a QFT gate list:** the product of the gate matrices with the first gate
rightmost, as for `circuitMatrix`. -/
noncomputable def qftCircuitMatrix (n : ℕ) (gs : List QFTGate) :
    Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  gs.foldl (fun M g => qftGateMatrix n g * M) 1

/-! ## The circuit -/

/-- **Stage `p` of the QFT circuit:** the Hadamard gate on qubit `p`, then, for
`m = p - 1, …, 1, 0`, the controlled `R_{p + 1 - m}` with control `m` and target `p`. -/
def qftStage (p : ℕ) : List QFTGate :=
  QFTGate.hadamard p ::
    (List.range p).reverse.map fun m => QFTGate.controlledR m p (p + 1 - m)

/-- **Hadamard and controlled-phase part of the QFT circuit on `n` qubits:** the stages at qubits
`n - 1, …, 1, 0`, most significant qubit first. -/
def qftRotationGates (n : ℕ) : List QFTGate :=
  (List.range n).reverse.flatMap qftStage

/-- **Reversal of the qubit order on `n` qubits:** the swaps of qubits `i` and `n - 1 - i` for
`i < n / 2`. -/
def qftSwapGates (n : ℕ) : List QFTGate :=
  (List.range (n / 2)).map fun i => QFTGate.swap i (n - 1 - i)

/-- **Exact QFT circuit on `n` qubits:** `qftRotationGates n`, then `qftSwapGates n`. -/
def qftGates (n : ℕ) : List QFTGate :=
  qftRotationGates n ++ qftSwapGates n

/-! ## Private: sums over one qubit, single-qubit gate algebra -/

private theorem qBit_eq_one_iff_testBit (k i : ℕ) : qBit k i = 1 ↔ i.testBit k = true := by
  constructor
  · intro h
    have hv : (i / 2 ^ k) % 2 = 1 := by
      have hval := congrArg Fin.val h
      simpa [qBit] using hval
    rw [Nat.testBit_eq_decide_div_mod_eq, hv]
    rfl
  · intro h
    rw [Nat.testBit_eq_decide_div_mod_eq] at h
    have hv : (i / 2 ^ k) % 2 = 1 := of_decide_eq_true h
    apply Fin.ext
    simpa [qBit] using hv

private theorem sum_agree_off_eq {n p : ℕ} (hp : p < n) (s : Fin (2 ^ n))
    (f : Fin (2 ^ n) → ℂ) :
    (∑ t : Fin (2 ^ n),
        if ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val then f t else 0) =
      ∑ b : Fin 2, f (setQBit n p b s) := by
  have hmem : ∀ t : Fin (2 ^ n),
      (∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val) →
      ∃ b : Fin 2, setQBit n p b s = t := by
    intro t ht
    refine ⟨qBit p t.val, ?_⟩
    apply fin_eq_of_qBit_eq
    intro k hk
    by_cases hkp : k = p
    · subst hkp
      exact qBit_setQBit_self hp _ _
    · have h2 : qBit k (setQBit n p (qBit p t.val) s).val = qBit k s.val :=
        qBit_setQBit_of_ne hkp _ _
      rw [h2]
      exact ht ⟨k, hk⟩ hkp
  have hmaps : ∀ b : Fin 2, ∀ k : Fin n, k.val ≠ p →
      qBit k.val s.val = qBit k.val (setQBit n p b s).val := by
    intro b k hk
    exact (qBit_setQBit_of_ne hk b s).symm
  have hinj : ∀ b1 b2 : Fin 2,
      setQBit n p b1 s = setQBit n p b2 s → b1 = b2 := by
    intro b1 b2 h
    have h1 := congrArg (fun t : Fin (2 ^ n) => qBit p t.val) h
    simp only [qBit_setQBit_self hp] at h1
    exact h1
  have hsum : (∑ b ∈ Finset.univ, f (setQBit n p b s)) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) =>
        ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val), f t := by
    apply Finset.sum_bij (fun b _ => setQBit n p b s)
    · intro b _
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact hmaps b
    · intro b1 _ b2 _ h
      exact hinj b1 b2 h
    · intro t ht
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at ht
      obtain ⟨b, rfl⟩ := hmem t ht
      exact ⟨b, Finset.mem_univ b, rfl⟩
    · intro b _
      rfl
  have hfilter : (∑ t : Fin (2 ^ n),
        if ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val then f t else 0) =
      ∑ t ∈ Finset.univ.filter (fun t : Fin (2 ^ n) =>
        ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val), f t :=
    (Finset.sum_filter _ _).symm
  rw [hfilter]
  exact hsum.symm

private theorem singleQubitGate_mul {n p : ℕ} (hp : p < n) (U V : Matrix (Fin 2) (Fin 2) ℂ) :
    singleQubitGate n p U * singleQubitGate n p V = singleQubitGate n p (U * V) := by
  ext s t
  simp only [Matrix.mul_apply, singleQubitGate, Matrix.of_apply, ite_mul, zero_mul]
  rw [sum_agree_off_eq hp s]
  simp only [qBit_setQBit_self hp]
  by_cases hst : ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val
  · have hset : ∀ b : Fin 2, ∀ k : Fin n, k.val ≠ p →
        qBit k.val (setQBit n p b s).val = qBit k.val t.val := by
      intro b k hk
      rw [qBit_setQBit_of_ne hk b s]
      exact hst k hk
    have hif : ∀ b : Fin 2, (if ∀ k : Fin n, k.val ≠ p →
        qBit k.val (setQBit n p b s).val = qBit k.val t.val
        then V b (qBit p t.val) else 0) = V b (qBit p t.val) :=
      fun b => ite_eq_left (hset b)
    simp only [hif, ite_eq_left hst]
  · have hset : ∀ b : Fin 2, ¬ ∀ k : Fin n, k.val ≠ p →
        qBit k.val (setQBit n p b s).val = qBit k.val t.val := by
      intro b hcon
      apply hst
      intro k hk
      rw [← qBit_setQBit_of_ne hk b s]
      exact hcon k hk
    have hif : ∀ b : Fin 2, (if ∀ k : Fin n, k.val ≠ p →
        qBit k.val (setQBit n p b s).val = qBit k.val t.val
        then V b (qBit p t.val) else 0) = 0 :=
      fun b => ite_eq_right (hset b)
    simp only [hif, mul_zero, Finset.sum_const_zero, ite_eq_right hst]

private theorem conjTranspose_singleQubitGate (n p : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ) :
    (singleQubitGate n p U)ᴴ = singleQubitGate n p Uᴴ := by
  ext s t
  simp only [Matrix.conjTranspose_apply, singleQubitGate, Matrix.of_apply]
  rw [apply_ite star]
  simp only [star_zero]
  have hsymm : (∀ k : Fin n, k.val ≠ p → qBit k.val t.val = qBit k.val s.val) ↔
      (∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val) := by
    constructor <;> intro h k hk <;> exact (h k hk).symm
  simp only [hsymm]

private theorem singleQubitGate_one (n p : ℕ) : singleQubitGate n p 1 = 1 := by
  ext s t
  simp only [singleQubitGate, Matrix.of_apply, Matrix.one_apply]
  by_cases heq : s = t
  · subst heq
    simp
  · by_cases hst : ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val
    · have hne : qBit p s.val ≠ qBit p t.val := by
        intro hcon
        apply heq
        apply fin_eq_of_qBit_eq
        intro k hk
        by_cases hkp : k = p
        · subst hkp
          exact hcon
        · exact hst ⟨k, hk⟩ hkp
      simp only [ite_eq_left hst, ite_eq_right hne, ite_eq_right heq]
    · simp only [ite_eq_right hst, ite_eq_right heq]

/-! ## Unitarity, well-formedness and gate counts -/

/-- The Hadamard matrix is unitary. -/
theorem hadamard_mem_unitaryGroup : hadamard ∈ Matrix.unitaryGroup (Fin 2) ℂ := by
  have hsqrt : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hc : ((Real.sqrt 2 : ℝ) : ℂ) ^ 2 = 2 := by exact_mod_cast hsqrt
  have hne : ((Real.sqrt 2 : ℝ) : ℂ) ≠ 0 := by
    exact_mod_cast Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)
  have key : ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ ^ 2 * 2 = 1 := by
    rw [← hc, inv_pow, inv_mul_cancel₀ (pow_ne_zero 2 hne)]
  rw [Matrix.mem_unitaryGroup_iff']
  unfold hadamard
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.star_apply] <;>
    ring_nf <;> exact key

/-- A single-qubit gate of a unitary `2 × 2` matrix on a qubit below `n` is unitary. -/
theorem singleQubitGate_mem_unitaryGroup {n p : ℕ} (hp : p < n)
    {U : Matrix (Fin 2) (Fin 2) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin 2) ℂ) :
    singleQubitGate n p U ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [Matrix.mem_unitaryGroup_iff', Matrix.star_eq_conjTranspose,
    conjTranspose_singleQubitGate, singleQubitGate_mul hp]
  have h : Uᴴ * U = 1 := by
    have hstar := Matrix.mem_unitaryGroup_iff'.mp hU
    rwa [Matrix.star_eq_conjTranspose] at hstar
  rw [h, singleQubitGate_one]

/-- A controlled phase by a complex number of modulus `1` is unitary. -/
theorem controlledPhase_mem_unitaryGroup (n c t : ℕ) {z : ℂ} (hz : ‖z‖ = 1) :
    controlledPhase n c t z ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  have hzU : z ∈ unitary ℂ := by
    rw [Unitary.mem_iff, ← starRingEnd_apply, RCLike.conj_mul, RCLike.mul_conj, hz]
    norm_num
  unfold controlledPhase
  rw [Matrix.diagonal_mem_unitary, Pi.mem_unitary_iff]
  intro s
  by_cases h : qBit c s.val = 1 ∧ qBit t s.val = 1
  · simp only [ite_eq_left h]
    exact hzU
  · simp only [ite_eq_right h]
    exact Submonoid.one_mem _

/-- The matrix of a well-formed QFT gate is unitary. -/
theorem qftGateMatrix_mem_unitaryGroup {n : ℕ} {g : QFTGate} (hg : QFTGateWellFormed n g) :
    qftGateMatrix n g ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  cases g with
  | hadamard p =>
    simp only [qftGateMatrix]
    exact singleQubitGate_mem_unitaryGroup hg hadamard_mem_unitaryGroup
  | controlledR c t k =>
    simp only [qftGateMatrix, controlledR]
    apply controlledPhase_mem_unitaryGroup
    have hexp : (2 * (Real.pi : ℂ) * Complex.I / (2 : ℂ) ^ k)
        = ((2 * Real.pi / 2 ^ k : ℝ) : ℂ) * Complex.I := by
      push_cast
      ring
    rw [hexp, Complex.norm_exp_ofReal_mul_I]
  | swap i j =>
    simp only [qftGateMatrix]
    exact gateMatrix_mem_unitaryGroup (qGateWellFormed_swap hg.1 hg.2)

/-- Every gate of the QFT circuit on `n` qubits is well-formed. -/
theorem qftGates_wellFormed (n : ℕ) : ∀ g ∈ qftGates n, QFTGateWellFormed n g := by
  intro g hg
  simp only [qftGates, qftRotationGates, qftSwapGates, List.mem_append, List.mem_flatMap,
    List.mem_reverse, List.mem_range, qftStage, List.mem_cons, List.mem_map] at hg
  rcases hg with hg | hg
  · obtain ⟨p, hp, hmem⟩ := hg
    rcases hmem with rfl | ⟨m, hm, rfl⟩
    · exact hp
    · exact ⟨by omega, hp, by omega⟩
  · obtain ⟨i, hi, rfl⟩ := hg
    exact ⟨by omega, by omega⟩

private theorem qftStage_length_aux (p : ℕ) : (qftStage p).length = p + 1 := by
  simp [qftStage]

/-- The Hadamard and controlled-phase part has `n * (n + 1) / 2` gates in total: stage `p`
contributes `p + 1` gates. -/
theorem qftRotationGates_length (n : ℕ) : (qftRotationGates n).length = n * (n + 1) / 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have hr : (List.range (n + 1)).reverse.flatMap qftStage =
        qftStage n ++ (List.range n).reverse.flatMap qftStage := by
      rw [List.range_succ, List.reverse_append, List.reverse_singleton, List.singleton_append,
        List.flatMap_cons]
    unfold qftRotationGates
    rw [hr, List.length_append, qftStage_length_aux]
    have ih' : ((List.range n).reverse.flatMap qftStage).length = n * (n + 1) / 2 := ih
    rw [ih']
    have key : (n + 1) * (n + 1 + 1) = n * (n + 1) + 2 * (n + 1) := by ring
    omega

/-- The reversal of the qubit order uses `n / 2` swaps. -/
theorem qftSwapGates_length (n : ℕ) : (qftSwapGates n).length = n / 2 := by
  simp [qftSwapGates]

/-- The exact QFT circuit on `n` qubits has at most `n ^ 2` gates. -/
theorem qftGates_length_le (n : ℕ) : (qftGates n).length ≤ n ^ 2 := by
  simp only [qftGates, List.length_append, qftRotationGates_length, qftSwapGates_length]
  by_cases hn : n ≤ 2
  · interval_cases n <;> decide
  · have hn2 : 2 < n := not_le.mp hn
    have h1 : 2 * (n * (n + 1) / 2) ≤ n * (n + 1) := by omega
    have h2 : 2 * (n / 2) ≤ n := by omega
    have h3 : 2 * n ≤ n * n := by nlinarith
    have e1 : n * (n + 1) = n * n + n := by ring
    have e2 : n ^ 2 = n * n := by ring
    omega

/-! ## Circuit matrices -/

private theorem qftCircuitMatrix_foldl_aux (n : ℕ) (hs : List QFTGate)
    (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) :
    hs.foldl (fun M g => qftGateMatrix n g * M) M =
      hs.foldl (fun M g => qftGateMatrix n g * M) 1 * M := by
  induction hs generalizing M with
  | nil => simp
  | cons g hs ih =>
    simp only [List.foldl_cons]
    have h1 := ih (qftGateMatrix n g * M)
    have h2 := ih (qftGateMatrix n g * 1)
    rw [h1, h2, mul_one, mul_assoc]

/-- The matrix of a concatenation is the matrix of the second list times that of the first. -/
theorem qftCircuitMatrix_append (n : ℕ) (gs hs : List QFTGate) :
    qftCircuitMatrix n (gs ++ hs) = qftCircuitMatrix n hs * qftCircuitMatrix n gs := by
  unfold qftCircuitMatrix
  rw [List.foldl_append, qftCircuitMatrix_foldl_aux]

private theorem qftCircuitMatrix_reverse_prod_aux (n : ℕ) (gs : List QFTGate) :
    gs.foldl (fun M g => qftGateMatrix n g * M) 1 =
      ((gs.map (qftGateMatrix n)).reverse).prod := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    simp only [List.foldl_cons, List.map_cons, List.reverse_cons, List.prod_append,
      List.prod_cons, List.prod_nil]
    rw [qftCircuitMatrix_foldl_aux, ih]

/-- The matrix of a gate list is the chronological product `circuitProd` of its gate
matrices. -/
theorem qftCircuitMatrix_eq_circuitProd (n : ℕ) (gs : List QFTGate) :
    qftCircuitMatrix n gs = circuitProd fun i : Fin gs.length => qftGateMatrix n gs[i] := by
  unfold qftCircuitMatrix circuitProd
  have hmap : List.ofFn (fun i : Fin gs.length => qftGateMatrix n gs[i]) =
      gs.map (qftGateMatrix n) :=
    List.ofFn_getElem_eq_map gs (qftGateMatrix n)
  rw [hmap]
  exact qftCircuitMatrix_reverse_prod_aux n gs

/-! ## Private: product states and gate actions -/

/-- Product state: the amplitude at `s` is the product over qubits `k < n` of
`v k (qBit k s)`. -/
private noncomputable def qftProdState (n : ℕ) (v : ℕ → Fin 2 → ℂ) : Fin (2 ^ n) → ℂ :=
  fun s => ∏ k : Fin n, v k.val (qBit k.val s.val)

/-- The one-qubit vector `(|0⟩ + ω |1⟩) / √2`. -/
private noncomputable def qftFactor (ω : ℂ) : Fin 2 → ℂ :=
  fun a => ((Real.sqrt 2 : ℝ) : ℂ)⁻¹ * if a = 1 then ω else 1

private theorem qftProdState_congr {n : ℕ} {v w : ℕ → Fin 2 → ℂ}
    (h : ∀ k < n, v k = w k) : qftProdState n v = qftProdState n w := by
  funext s
  simp only [qftProdState]
  apply Finset.prod_congr rfl
  intro k _
  rw [h _ k.isLt]

private theorem pi_single_eq_qftProdState (n : ℕ) (j : Fin (2 ^ n)) :
    (Pi.single j 1 : Fin (2 ^ n) → ℂ) =
      qftProdState n fun k => Pi.single (qBit k j.val) (1 : ℂ) := by
  funext s
  simp only [qftProdState]
  by_cases hsj : s = j
  · subst hsj
    rw [Pi.single_eq_same]
    symm
    apply Finset.prod_eq_one
    intro k _
    simp only [Pi.single_eq_same]
  · rw [Pi.single_eq_of_ne hsj]
    have hne : ∃ k : ℕ, k < n ∧ qBit k s.val ≠ qBit k j.val := by
      by_contra hall
      apply hsj
      apply fin_eq_of_qBit_eq
      intro k hkn
      by_contra hkne
      exact hall ⟨k, hkn, hkne⟩
    obtain ⟨k, hkn, hkne⟩ := hne
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ (⟨k, hkn⟩ : Fin n))
    exact Pi.single_eq_of_ne hkne 1

private theorem qftCircuitMatrix_mulVec (n : ℕ) (gs : List QFTGate) (ψ : Fin (2 ^ n) → ℂ) :
    qftCircuitMatrix n gs *ᵥ ψ = gs.foldl (fun φ g => qftGateMatrix n g *ᵥ φ) ψ := by
  have gen : ∀ (M : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ) (l : List QFTGate),
      (l.foldl (fun M g => qftGateMatrix n g * M) M) *ᵥ ψ =
        l.foldl (fun φ g => qftGateMatrix n g *ᵥ φ) (M *ᵥ ψ) := by
    intro M l
    induction l generalizing M with
    | nil => simp
    | cons g qs ih =>
      simp only [List.foldl_cons]
      rw [ih, Matrix.mulVec_mulVec]
  unfold qftCircuitMatrix
  rw [gen, Matrix.one_mulVec]

private theorem singleQubitGate_mulVec_qftProdState {n p : ℕ} (hp : p < n)
    (U : Matrix (Fin 2) (Fin 2) ℂ) (v : ℕ → Fin 2 → ℂ) :
    singleQubitGate n p U *ᵥ qftProdState n v =
      qftProdState n (Function.update v p (U *ᵥ v p)) := by
  funext s
  have hsplit : ∀ (w : ℕ → Fin 2 → ℂ) (t : Fin (2 ^ n)),
      qftProdState n w t = w p (qBit p t.val) *
        ∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n), w k.val (qBit k.val t.val) :=
    fun w t => (Finset.mul_prod_erase Finset.univ
      (fun k : Fin n => w k.val (qBit k.val t.val))
      (Finset.mem_univ (⟨p, hp⟩ : Fin n))).symm
  have hmem : ∀ k : Fin n, k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n) → k.val ≠ p := by
    intro k hk hkk
    simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
    exact hk (Fin.ext hkk)
  have hset : ∀ b : Fin 2, qftProdState n v (setQBit n p b s)
      = v p b * ∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n), v k.val (qBit k.val s.val) := by
    intro b
    have hrest : (∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n),
            v k.val (qBit k.val (setQBit n p b s).val))
        = ∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n), v k.val (qBit k.val s.val) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [qBit_setQBit_of_ne (hmem k hk)]
    rw [hsplit v (setQBit n p b s), qBit_setQBit_self hp b s, hrest]
  have hupd : qftProdState n (Function.update v p (U *ᵥ v p)) s
      = (U *ᵥ v p) (qBit p s.val) *
        ∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n), v k.val (qBit k.val s.val) := by
    have hrest : (∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n),
            Function.update v p (U *ᵥ v p) k.val (qBit k.val s.val))
        = ∏ k ∈ Finset.univ.erase (⟨p, hp⟩ : Fin n), v k.val (qBit k.val s.val) := by
      apply Finset.prod_congr rfl
      intro k hk
      rw [Function.update_of_ne (hmem k hk)]
    rw [hsplit _ s, Function.update_self, hrest]
  have hLHS : (singleQubitGate n p U *ᵥ qftProdState n v) s =
      ∑ b : Fin 2, U (qBit p s.val) (qBit p (setQBit n p b s).val) *
        qftProdState n v (setQBit n p b s) := by
    have hsum := sum_agree_off_eq hp s
      (fun t => U (qBit p s.val) (qBit p t.val) * qftProdState n v t)
    simp only [Matrix.mulVec, dotProduct, singleQubitGate, Matrix.of_apply,
      ite_mul, zero_mul]
    exact hsum
  rw [hLHS, hupd]
  simp only [qBit_setQBit_self hp, hset, ← mul_assoc, ← Finset.sum_mul]
  congr 1

private theorem controlledPhase_mulVec_qftProdState {n c t : ℕ} (hc : c < n) (ht : t < n)
    (hct : c ≠ t) (z : ℂ) (b : Fin 2) (v : ℕ → Fin 2 → ℂ) (hv : v c = Pi.single b 1) :
    controlledPhase n c t z *ᵥ qftProdState n v =
      qftProdState n
        (Function.update v t fun a => (if b = 1 ∧ a = 1 then z else 1) * v t a) := by
  funext s
  simp only [controlledPhase, Matrix.mulVec_diagonal, qftProdState]
  by_cases hcb : qBit c s.val = b
  · have hdiag : (if qBit c s.val = 1 ∧ qBit t s.val = 1 then z else 1)
        = (if b = 1 ∧ qBit t s.val = 1 then z else 1) := by rw [hcb]
    have hsplit : ∀ w : ℕ → Fin 2 → ℂ,
        ∏ k : Fin n, w k.val (qBit k.val s.val) = w t (qBit t s.val) *
          ∏ k ∈ Finset.univ.erase (⟨t, ht⟩ : Fin n), w k.val (qBit k.val s.val) := by
      intro w
      simp only [← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨t, ht⟩ : Fin n))]
    have hRt : ∏ k : Fin n, Function.update v t
          (fun a => (if b = 1 ∧ a = 1 then z else 1) * v t a) k.val (qBit k.val s.val)
        = ((if b = 1 ∧ qBit t s.val = 1 then z else 1) * v t (qBit t s.val)) *
        ∏ k ∈ Finset.univ.erase (⟨t, ht⟩ : Fin n), v k.val (qBit k.val s.val) := by
      rw [hsplit]
      congr 1
      · simp only [Function.update_self]
      · apply Finset.prod_congr rfl
        intro k hk
        have hkt : k.val ≠ t := by
          simp only [Finset.mem_erase, Finset.mem_univ, and_true] at hk
          exact fun h => hk (Fin.ext h)
        simp only [Function.update_of_ne hkt]
    rw [hdiag, hsplit, hRt]
    ring
  · have hzero : v c (qBit c s.val) = 0 := by
      rw [hv]
      exact Pi.single_eq_of_ne hcb 1
    have hprod0 : ∏ k : Fin n, v k.val (qBit k.val s.val) = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨c, hc⟩ : Fin n))
      exact hzero
    have hRHS0 : ∏ k : Fin n, Function.update v t
          (fun a => (if b = 1 ∧ a = 1 then z else 1) * v t a) k.val (qBit k.val s.val)
        = 0 := by
      apply Finset.prod_eq_zero (Finset.mem_univ (⟨c, hc⟩ : Fin n))
      simp only
      rw [Function.update_of_ne hct]
      exact hzero
    rw [hprod0, hRHS0, mul_zero]

private theorem swap_mulVec_qftProdState {n i j : ℕ} (hij : i < j) (hj : j < n)
    (v : ℕ → Fin 2 → ℂ) :
    gateMatrix n (i, j, swapEntries) *ᵥ qftProdState n v =
      qftProdState n fun k => v (Equiv.swap i j k) := by
  have hi : i < n := lt_trans hij hj
  rw [← applyGate_eq_gateMatrix_mulVec (qGateWellFormed_swap hij hj)]
  funext s
  rw [applyGate_swap hij hj]
  simp only [qftProdState]
  have hbits : ∀ k : Fin n, qBit k.val
      (setQBit n i (qBit j s.val) (setQBit n j (qBit i s.val) s)).val
      = qBit (Equiv.swap i j k.val) s.val := by
    intro k
    by_cases hki : k.val = i
    · rw [hki, Equiv.swap_apply_left, qBit_setQBit_self hi]
    · by_cases hkj : k.val = j
      · rw [hkj, Equiv.swap_apply_right, qBit_setQBit_of_ne hij.ne',
          qBit_setQBit_self hj]
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj, qBit_setQBit_of_ne hki,
          qBit_setQBit_of_ne hkj]
  have hswapmem : ∀ k : Fin n, Equiv.swap i j k.val < n := by
    intro k
    by_cases hki : k.val = i
    · rw [hki, Equiv.swap_apply_left]
      exact hj
    · by_cases hkj : k.val = j
      · rw [hkj, Equiv.swap_apply_right]
        exact hi
      · rw [Equiv.swap_apply_of_ne_of_ne hki hkj]
        exact k.isLt
  have hinv : ∀ a : ℕ, Equiv.swap i j (Equiv.swap i j a) = a := by
    intro a
    by_cases hai : a = i
    · rw [hai, Equiv.swap_apply_left, Equiv.swap_apply_right]
    · by_cases haj : a = j
      · rw [haj, Equiv.swap_apply_right, Equiv.swap_apply_left]
      · rw [Equiv.swap_apply_of_ne_of_ne hai haj,
          Equiv.swap_apply_of_ne_of_ne hai haj]
  let e : Fin n ≃ Fin n :=
    { toFun := fun k => ⟨Equiv.swap i j k.val, hswapmem k⟩
      invFun := fun k => ⟨Equiv.swap i j k.val, hswapmem k⟩
      left_inv := fun k => Fin.ext (hinv k.val)
      right_inv := fun k => Fin.ext (hinv k.val) }
  have h1 : ∀ k : Fin n, v k.val
      (qBit k.val (setQBit n i (qBit j s.val) (setQBit n j (qBit i s.val) s)).val)
      = (fun k : Fin n => v (Equiv.swap i j k.val) (qBit k.val s.val)) (e k) := by
    intro k
    simp only
    have he : (e k).val = Equiv.swap i j k.val := rfl
    rw [hbits k, he, hinv]
  refine Finset.prod_congr rfl (fun k _ => h1 k) |>.trans
    (Equiv.prod_comp e fun k : Fin n => v (Equiv.swap i j k.val) (qBit k.val s.val))

/-! ## Private: phases, stages and the reversal -/

private theorem qft_stage_phase (p j : ℕ) :
    ((if qBit p j = 1 then (-1 : ℂ) else 1) *
        ∏ m ∈ Finset.range p,
          if qBit m j = 1 then Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1) =
      Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (p + 1)) := by
  have hsum : ∀ (q r : ℕ),
      r % 2 ^ (q + 1) = ∑ m ∈ Finset.range (q + 1), (qBit m r).val * 2 ^ m := by
    intro q r
    induction q with
    | zero => simp [qBit]
    | succ q IH =>
      rw [Finset.sum_range_succ, ← IH]
      have hpow : (2 : ℕ) ^ (q + 1 + 1) = 2 * 2 ^ (q + 1) := by
        rw [pow_succ]
        ring
      rw [hpow]
      have h1 : 2 ^ (q + 1) * (r / 2 ^ (q + 1)) + r % 2 ^ (q + 1) = r :=
        Nat.div_add_mod _ _
      have h2 : 2 * ((r / 2 ^ (q + 1)) / 2) + (r / 2 ^ (q + 1)) % 2 =
          r / 2 ^ (q + 1) := Nat.div_add_mod _ _
      have key : (2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2) + r % 2 ^ (q + 1)) +
          ((r / 2 ^ (q + 1)) / 2) * (2 * 2 ^ (q + 1)) = r := by
        calc (2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2) + r % 2 ^ (q + 1)) +
                ((r / 2 ^ (q + 1)) / 2) * (2 * 2 ^ (q + 1))
            = 2 ^ (q + 1) * (2 * ((r / 2 ^ (q + 1)) / 2) + (r / 2 ^ (q + 1)) % 2) +
                r % 2 ^ (q + 1) := by ring
          _ = 2 ^ (q + 1) * (r / 2 ^ (q + 1)) + r % 2 ^ (q + 1) := by rw [h2]
          _ = r := h1
      have hb : (r / 2 ^ (q + 1)) % 2 ≤ 1 := by
        have hlt : (r / 2 ^ (q + 1)) % 2 < 2 := Nat.mod_lt _ (by norm_num)
        omega
      have hMb : 2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2) ≤ 2 ^ (q + 1) := by
        calc 2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2)
            ≤ 2 ^ (q + 1) * 1 := Nat.mul_le_mul_left _ hb
          _ = 2 ^ (q + 1) := mul_one _
      have hr : r % 2 ^ (q + 1) < 2 ^ (q + 1) := Nat.mod_lt _ (by positivity)
      have hbound : 2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2) + r % 2 ^ (q + 1) <
          2 * 2 ^ (q + 1) := by omega
      have hmod : r % (2 * 2 ^ (q + 1)) =
          2 ^ (q + 1) * ((r / 2 ^ (q + 1)) % 2) + r % 2 ^ (q + 1) := by
        conv_lhs => rw [← key]
        rw [Nat.add_mul_mod_self_right, Nat.mod_eq_of_lt hbound]
      rw [hmod]
      have hqb : (qBit (q + 1) r).val = (r / 2 ^ (q + 1)) % 2 := rfl
      rw [hqb]
      ac_rfl
  have hdiv : 2 ^ (p + 1) * (j / 2 ^ (p + 1)) + j % 2 ^ (p + 1) = j :=
    Nat.div_add_mod _ _
  have hP : (2 : ℂ) ^ (p + 1) ≠ 0 := pow_ne_zero _ (by norm_num)
  have hexp : 2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (p + 1) =
      ((j / 2 ^ (p + 1) : ℕ) : ℂ) * (2 * Real.pi * Complex.I) +
        2 * Real.pi * Complex.I * ((j % 2 ^ (p + 1) : ℕ) : ℂ) / 2 ^ (p + 1) := by
    conv_lhs => rw [← hdiv]
    push_cast
    field_simp
  rw [hexp, Complex.exp_add, Complex.exp_nat_mul_two_pi_mul_I, one_mul]
  have hR : ((j % 2 ^ (p + 1) : ℕ) : ℂ) =
      ∑ m ∈ Finset.range (p + 1), ((qBit m j).val : ℂ) * 2 ^ m := by
    rw [hsum, Nat.cast_sum]
    refine Finset.sum_congr rfl (fun m _ => by push_cast; ring)
  rw [hR]
  have hE : 2 * Real.pi * Complex.I *
        (∑ m ∈ Finset.range (p + 1), ((qBit m j).val : ℂ) * 2 ^ m) / 2 ^ (p + 1) =
      ∑ m ∈ Finset.range (p + 1),
        ((qBit m j).val : ℂ) * (2 * Real.pi * Complex.I * 2 ^ m / 2 ^ (p + 1)) := by
    rw [Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl (fun m _ => by ring)
  have hfac : ∀ m ∈ Finset.range p,
      Complex.exp (((qBit m j).val : ℂ) * (2 * Real.pi * Complex.I * 2 ^ m / 2 ^ (p + 1))) =
        (if qBit m j = 1 then
          Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1) := by
    intro m hm
    rw [Finset.mem_range] at hm
    by_cases hb : qBit m j = 1
    · have hval : (qBit m j).val = 1 := Fin.ext_iff.mp hb
      have hsplit : (2 : ℂ) ^ (p + 1) = 2 ^ (p + 1 - m) * 2 ^ m := by
        rw [← pow_add]
        congr 1
        omega
      have h2m : (2 : ℂ) ^ m ≠ 0 := pow_ne_zero _ (by norm_num)
      rw [ite_eq_left hb]
      simp only [hval, Nat.cast_one, one_mul]
      rw [hsplit, mul_div_mul_right _ _ h2m]
    · have hne1 : (qBit m j).val ≠ 1 := fun h => hb (Fin.ext h)
      have h2 := (qBit m j).isLt
      have hval0 : (qBit m j).val = 0 := by omega
      rw [ite_eq_right hb]
      simp only [hval0, Nat.cast_zero, zero_mul, Complex.exp_zero]
  have hlast : Complex.exp (((qBit p j).val : ℂ) *
      (2 * Real.pi * Complex.I * 2 ^ p / 2 ^ (p + 1))) =
      (if qBit p j = 1 then (-1 : ℂ) else 1) := by
    by_cases hb : qBit p j = 1
    · have hval : (qBit p j).val = 1 := Fin.ext_iff.mp hb
      have hpi : 2 * Real.pi * Complex.I * (2 : ℂ) ^ p / 2 ^ (p + 1) =
          Real.pi * Complex.I := by
        have hPs : (2 : ℂ) ^ (p + 1) = 2 ^ p * 2 := by rw [pow_succ]
        have h2p : (2 : ℂ) ^ p ≠ 0 := pow_ne_zero _ (by norm_num)
        have hcomm : (2 : ℂ) ^ p * 2 = 2 * 2 ^ p := mul_comm _ _
        rw [hPs, hcomm, mul_div_mul_right _ _ h2p]
        ring
      rw [ite_eq_left hb]
      simp only [hval, Nat.cast_one, one_mul, hpi, Complex.exp_pi_mul_I]
    · have hne1 : (qBit p j).val ≠ 1 := fun h => hb (Fin.ext h)
      have h2 := (qBit p j).isLt
      have hval0 : (qBit p j).val = 0 := by omega
      rw [ite_eq_right hb]
      simp only [hval0, Nat.cast_zero, zero_mul, Complex.exp_zero]
  have hprod : (∏ m ∈ Finset.range p,
      Complex.exp (((qBit m j).val : ℂ) * (2 * Real.pi * Complex.I * 2 ^ m / 2 ^ (p + 1)))) =
      ∏ m ∈ Finset.range p,
        if qBit m j = 1 then
          Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1 :=
    Finset.prod_congr rfl hfac
  rw [hE, Complex.exp_sum, Finset.prod_range_succ, hlast, hprod, mul_comm]

private theorem qftStage_foldl {n p : ℕ} (hp : p < n) (j : ℕ) (v : ℕ → Fin 2 → ℂ)
    (hv : ∀ m ≤ p, v m = Pi.single (qBit m j) 1) :
    (qftStage p).foldl (fun φ g => qftGateMatrix n g *ᵥ φ) (qftProdState n v) =
      qftProdState n (Function.update v p
        (qftFactor (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (p + 1))))) := by
  have hH : hadamard *ᵥ v p =
      qftFactor (if qBit p j = 1 then (-1 : ℂ) else 1) := by
    rw [hv p le_rfl, Matrix.mulVec_single_one]
    by_cases hb : qBit p j = 1
    · rw [hb]
      funext a
      by_cases ha : a = 1
      · subst ha
        simp [Matrix.col_apply, hadamard, qftFactor, smul_eq_mul,
          Matrix.cons_val_one]
      · have ha0 : a = 0 := by
          have hne1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
          have h2 := a.isLt
          have hval0 : a.val = 0 := by omega
          exact Fin.ext hval0
        subst ha0
        simp [Matrix.col_apply, hadamard, qftFactor, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
    · rw [ite_eq_right hb]
      have h0 : qBit p j = 0 := by
        have hne1 : (qBit p j).val ≠ 1 := fun h => hb (Fin.ext h)
        have h2 := (qBit p j).isLt
        have hval0 : (qBit p j).val = 0 := by omega
        exact Fin.ext hval0
      rw [h0]
      funext a
      by_cases ha : a = 1
      · subst ha
        simp [Matrix.col_apply, hadamard, qftFactor, smul_eq_mul,
          Matrix.cons_val_zero, Matrix.cons_val_one]
      · have ha0 : a = 0 := by
          have hne1 : a.val ≠ 1 := fun h => ha (Fin.ext h)
          have h2 := a.isLt
          have hval0 : a.val = 0 := by omega
          exact Fin.ext hval0
        subst ha0
        simp [Matrix.col_apply, hadamard, qftFactor, smul_eq_mul,
          Matrix.cons_val_zero]
  have haux : ∀ (ms : List ℕ), (∀ m ∈ ms, m < p) → ∀ (ω : ℂ),
      (ms.map (fun m => QFTGate.controlledR m p (p + 1 - m))).foldl
          (fun φ g => qftGateMatrix n g *ᵥ φ)
          (qftProdState n (Function.update v p (qftFactor ω))) =
        qftProdState n (Function.update v p (qftFactor (ω *
          (ms.map (fun m => if qBit m j = 1 then
            Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1)).prod))) := by
    intro ms
    induction ms with
    | nil =>
      intro _ ω
      simp
    | cons a tl IH =>
      intro hall ω
      have ha : a < p := hall a (by simp)
      have htl : ∀ m ∈ tl, m < p := fun m hm => hall m (by simp [hm])
      rw [List.map_cons, List.foldl_cons]
      have hgate : qftGateMatrix n (QFTGate.controlledR a p (p + 1 - a)) *ᵥ
          qftProdState n (Function.update v p (qftFactor ω)) =
          qftProdState n (Function.update v p (qftFactor (ω *
            (if qBit a j = 1 then
              Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - a)) else 1)))) := by
        have hvan : a < n := lt_trans ha hp
        have hane : a ≠ p := ne_of_lt ha
        have hw : Function.update v p (qftFactor ω) a =
            Pi.single (qBit a j) 1 := by
          rw [Function.update_of_ne hane]
          exact hv a (le_of_lt ha)
        have hact := controlledPhase_mulVec_qftProdState hvan hp hane
          (Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - a)))
          (qBit a j) (Function.update v p (qftFactor ω)) hw
        rw [show qftGateMatrix n (QFTGate.controlledR a p (p + 1 - a)) =
          controlledPhase n a p
            (Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - a))) from rfl]
        rw [hact]
        congr 1
        rw [Function.update_idem]
        congr 1
        funext b
        simp only [Function.update_self, qftFactor]
        by_cases hbq : qBit a j = 1 <;> by_cases hba : b = 1 <;>
          simp [hbq, hba]; ring
      rw [hgate, IH htl, List.map_cons, List.prod_cons, mul_assoc]
  have hprod : (((List.range p).reverse.map (fun m => if qBit m j = 1 then
      Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1)).prod) =
      ∏ m ∈ Finset.range p, (if qBit m j = 1 then
        Complex.exp (2 * Real.pi * Complex.I / 2 ^ (p + 1 - m)) else 1) := by
    rw [List.map_reverse, List.prod_reverse]
    rw [← List.prod_toFinset _ List.nodup_range, List.toFinset_range]
  have hmem : ∀ m ∈ (List.range p).reverse, m < p :=
    fun m hm => List.mem_range.mp (List.mem_reverse.mp hm)
  have hstage : qftStage p = QFTGate.hadamard p ::
      ((List.range p).reverse.map fun m => QFTGate.controlledR m p (p + 1 - m)) := rfl
  rw [hstage, List.foldl_cons]
  have hfirst : qftGateMatrix n (QFTGate.hadamard p) *ᵥ qftProdState n v =
      qftProdState n (Function.update v p
        (qftFactor (if qBit p j = 1 then (-1 : ℂ) else 1))) := by
    rw [show qftGateMatrix n (QFTGate.hadamard p) =
      singleQubitGate n p hadamard from rfl]
    rw [singleQubitGate_mulVec_qftProdState hp, hH]
  rw [hfirst, haux _ hmem _, hprod, qft_stage_phase]

private theorem qftRotation_foldl {n m : ℕ} (hm : m ≤ n) (j : ℕ) (v : ℕ → Fin 2 → ℂ)
    (hv : ∀ q < m, v q = Pi.single (qBit q j) 1) :
    ((List.range m).reverse.flatMap qftStage).foldl (fun φ g => qftGateMatrix n g *ᵥ φ)
        (qftProdState n v) =
      qftProdState n fun q =>
        if q < m then
          qftFactor (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (q + 1)))
        else v q := by
  have hgen : ∀ (m : ℕ) (v : ℕ → Fin 2 → ℂ), m ≤ n →
      (∀ q < m, v q = Pi.single (qBit q j) 1) →
      ((List.range m).reverse.flatMap qftStage).foldl
          (fun φ g => qftGateMatrix n g *ᵥ φ) (qftProdState n v) =
        qftProdState n fun q =>
          if q < m then
            qftFactor (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (q + 1)))
          else v q := by
    intro m
    induction m with
    | zero =>
      intro v _ _
      rw [show (List.range 0).reverse.flatMap qftStage = [] from rfl,
        List.foldl_nil]
      apply qftProdState_congr
      intro k _
      have hk0 : ¬ k < 0 := by omega
      simp [hk0]
    | succ m IH =>
      intro v hm hv
      rw [List.range_succ, List.reverse_append]
      simp only [List.reverse_singleton, List.singleton_append]
      rw [List.flatMap_cons, List.foldl_append]
      have hstage := qftStage_foldl (by omega : m < n) j v
        (fun q hq => hv q (by omega))
      rw [hstage]
      have hIH := IH (Function.update v m
        (qftFactor (Complex.exp (2 * Real.pi * Complex.I * (j : ℂ) / 2 ^ (m + 1)))))
        (by omega) (fun q hq => by
          rw [Function.update_of_ne (by omega : q ≠ m)]
          exact hv q (by omega))
      rw [hIH]
      apply qftProdState_congr
      intro k _
      by_cases hkm : k < m
      · simp [hkm, show k < m + 1 from by omega]
      · by_cases hke : k = m
        · subst hke
          simp [Function.update_self]
        · simp [hkm, show ¬ k < m + 1 from by omega, Function.update_of_ne hke]
  exact hgen m v hm hv

private theorem swap_prefix_foldl {n m : ℕ} (hm : m ≤ n / 2) (v : ℕ → Fin 2 → ℂ) :
    ((List.range m).map fun i => QFTGate.swap i (n - 1 - i)).foldl
        (fun φ g => qftGateMatrix n g *ᵥ φ) (qftProdState n v) =
      qftProdState n fun k => v (if k < m ∨ n - m ≤ k then n - 1 - k else k) := by
  revert hm
  induction m with
  | zero =>
    intro hm
    simp only [List.range_zero, List.map_nil, List.foldl_nil]
    apply qftProdState_congr
    intro k hk
    have hc : ¬ (k < 0 ∨ n - 0 ≤ k) := by omega
    simp only [hc, ite_false]
  | succ m ih =>
    intro hm
    have hm' : m ≤ n / 2 := by omega
    have hlt1 : m < n - 1 - m := by omega
    have hlt2 : n - 1 - m < n := by omega
    rw [List.range_succ, List.map_append, List.foldl_append]
    simp only [List.map_cons, List.map_nil, List.foldl_cons, List.foldl_nil]
    rw [ih hm']
    simp only [qftGateMatrix]
    rw [swap_mulVec_qftProdState hlt1 hlt2]
    refine qftProdState_congr fun k hk => ?_
    congr 1
    by_cases hkm : k = m
    · subst hkm
      rw [Equiv.swap_apply_left]
      split <;> split <;> omega
    · by_cases hkj : k = n - 1 - m
      · subst hkj
        rw [Equiv.swap_apply_right]
        split <;> split <;> omega
      · rw [Equiv.swap_apply_of_ne_of_ne hkm hkj]
        split <;> split <;> omega

private theorem qftSwapGates_foldl (n : ℕ) (v : ℕ → Fin 2 → ℂ) :
    (qftSwapGates n).foldl (fun φ g => qftGateMatrix n g *ᵥ φ) (qftProdState n v) =
      qftProdState n fun k => v (n - 1 - k) := by
  have h := swap_prefix_foldl (n := n) (m := n / 2) (le_refl _) v
  simp only [qftSwapGates]
  rw [h]
  refine qftProdState_congr fun k hk => ?_
  congr 1
  split <;> omega

/-! ## The exact circuit -/

/-- **Exact circuit for the quantum Fourier transform.** On `n` qubits, the Hadamard gates and
controlled phases `R_k = diag(1, e^{2πi/2^k})` of `qftRotationGates n`, followed by the swaps of
`qftSwapGates n` that reverse the qubit order, multiply to the `2^n`-point quantum Fourier
transform matrix, whose `(a, c)` entry is `2^{-n/2} e^{2πi a c / 2^n}`; qubit `k` is bit `k` of
the basis index, least significant first.

Source: R. de Wolf, Quantum Computing: Lecture Notes, arXiv:1907.09415v6, Sections 4.4 and 4.5;
P. W. Shor, SIAM J. Comput. 26 (1997), 1484-1509, Section 4, equation (4.4). -/
theorem qftCircuitMatrix_qftGates (n : ℕ) :
    qftCircuitMatrix n (qftGates n) = qftMatrix (2 ^ n) := by
  apply Matrix.ext_of_mulVec_single
  intro j
  have hrot := qftRotation_foldl (n := n) (m := n) (j := j.val)
    (v := fun k => Pi.single (qBit k j.val) 1) (le_refl n) (fun q _ => rfl)
  have hLHS : qftCircuitMatrix n (qftGates n) *ᵥ Pi.single j 1 =
      qftProdState n fun k =>
        qftFactor (Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / 2 ^ (n - 1 - k + 1))) := by
    rw [qftCircuitMatrix_mulVec]
    simp only [qftGates]
    rw [List.foldl_append, pi_single_eq_qftProdState]
    simp only [qftRotationGates]
    rw [hrot, qftSwapGates_foldl]
    refine qftProdState_congr fun k hk => ?_
    have hkn : n - 1 - k < n := by omega
    simp only [hkn, ite_true]
  rw [hLHS]
  apply funext
  intro kk
  simp only [qftProdState, qftFactor]
  rw [Matrix.mulVec_single_one, Matrix.col_apply, qftMatrix_two_pow_apply]
  apply Finset.prod_congr rfl
  intro l _
  have hl : l.val < n := l.isLt
  have hexp : n - 1 - l.val + 1 = n - l.val := by omega
  rw [hexp]
  simp only [qBit_eq_one_iff_testBit]

end Cslib.Complexity.Classes.QuantumGates
