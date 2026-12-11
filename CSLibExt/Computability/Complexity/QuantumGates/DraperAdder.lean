/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import CSLibExt.Computability.Complexity.QuantumGates.QFTInexpressibility
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Draper's quantum Fourier-transform adder

Qubit `k` of an `n`-qubit register is bit `k` of the basis index, least significant first
(`qBit`), and `qftMatrix (2 ^ n)` is the `2^n`-point quantum Fourier transform.

* **Adding a constant.** `draperPhaseLayer n c` is the product of the `n` single-qubit phase gates
  `diag(1, e^{2πi c / 2^{n - j}})` on the qubits `j < n`. It is the diagonal matrix with entry
  `e^{2πi c y / 2^n}` at `|y⟩`, so conjugating it by the Fourier transform maps `|b⟩` to
  `|(b + c) mod 2^n⟩` in place, with no ancilla. Each of its phase gates is a product of at most
  `n - j` rotations `R_k = diag(1, e^{2πi/2^k})`, one for each bit of `c` below `n - j` that is `1`.
* **Adding a register.** On `n + n` qubits, `draperRegisterGates n` lists the controlled
  rotations from the bits of a first register to the Fourier qubits of a second. They multiply to
  the diagonal matrix with entry `e^{2πi a y / 2^n}` at `|a⟩|y⟩`, and conjugating them by the
  Fourier transform of the second register maps `|a⟩|b⟩` to `|a⟩|(a + b) mod 2^n⟩`. There are
  `n (n + 1) / 2` of these rotations.
* **The banded transform.** `qftBandedGates n kmax` drops from the exact circuit `qftGates n` its
  controlled rotations `R_k` with `k > kmax`. Each dropped gate is within `2π / 2^k` of the
  identity in the operator norm, and the telescoping bound `norm_circuit_sub_le` adds these
  distances, so the banded circuit is within `2π n / 2^kmax` of the transform. It has at most
  `n (kmax + 1) + ⌊n / 2⌋` gates. Conjugating the phase layer by it instead of by the transform
  moves the adder by at most `4π n / 2^kmax`.

The norm on matrices is the operator norm of `Matrix.Norms.L2Operator`. The main result is
`draper_qft_phase_adder`.

Source: S. Beauregard, *Circuit for Shor's algorithm using 2n+3 qubits*, arXiv:quant-ph/0205095v3
(2003), Section 2.1, Fig. 2 and Section 2.5; A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä,
*Approximate quantum Fourier transform and decoherence*, arXiv:quant-ph/9601018v1 (1996),
Section 3.
-/

@[expose] public section

namespace Cslib.Complexity.Classes.QuantumGates

set_option autoImplicit false

open scoped Matrix BigOperators Kronecker Matrix.Norms.L2Operator
open MathlibExt.QuantumInformation.Finite.QuantumFourierTransform
open MathlibExt.Quantum.UnitaryErrorBudget

/-! ## Definitions -/

/-- **Draper phase layer on $n$ qubits.** For natural numbers $n$ and $c$, number the qubits of an
$n$-qubit register $0, \dots, n - 1$, qubit $j$ being bit $j$ of the basis index, least
significant first. The phase layer is the product of the $n$ single-qubit phase gates
$\operatorname{diag}(1, e^{2\pi i c / 2^{n - j}})$, the gate for qubit $j$ acting on qubit $j$, over
$j = 0, \dots, n - 1$.

Source: introduced here, for the one-qubit gates $A_i$ of the adder $\phi\mathrm{ADD}(a)$ of a
classical value $a$ in Section 2.1 and Fig. 3 of S. Beauregard, *Circuit for Shor's algorithm
using $2n + 3$ qubits*, arXiv:quant-ph/0205095v3 (2003), which are described there, for a register
of $n + 1$ qubits holding a quantum Fourier transform, as the products on each qubit of the
conditional phase shifts of Draper's addition circuit in its Fig. 2, with their controls replaced
by the classical bits of $a$. -/
noncomputable def draperPhaseLayer (n c : ℕ) : Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
  (List.ofFn fun j : Fin n => singleQubitGate n j
    (Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (n - j.val))])).prod

/-- **Controlled rotations of Draper's adder of two registers.** For a natural number $n$, take a
register of $n + n$ qubits, qubit $k$ being bit $k$ of the basis index, least significant first,
with a first register in the qubits $0, \dots, n - 1$ and a second register in the qubits
$n, \dots, 2n - 1$, and write $R_k = \operatorname{diag}(1, e^{2\pi i/2^k})$. The list holds, for
$j = 0, \dots, n - 1$ in turn and then $l = 0, \dots, n - j - 1$ in turn, the controlled
$R_{n - j - l}$ with control qubit $l$ of the first register and target qubit $j$ of the second
register (qubit $n + j$).

Source: introduced here, for the conditional phase shifts of Draper's addition circuit in Fig. 2 of
S. Beauregard, *Circuit for Shor's algorithm using $2n + 3$ qubits*, arXiv:quant-ph/0205095v3
(2003), which are drawn there for a first register holding a number $a$ with bits
$a_0, \dots, a_{n - 1}$ and a second register holding the quantum Fourier transform $\phi(b)$ of a
number $b$, with qubits $\phi_0(b), \dots, \phi_{n - 1}(b)$: for each $m < n$, the controlled
$R_k$ on $\phi_m(b)$, our qubit $n - 1 - m$ of the second register, has control $a_{m + 1 - k}$
for $1 \le k \le m + 1$, and the gates on $\phi_m(b)$ come in the order $k = 1, \dots, m + 1$. -/
def draperRegisterGates (n : ℕ) : List QFTGate :=
  (List.range n).flatMap fun j =>
    (List.range (n - j)).map fun l => QFTGate.controlledR l (n + j) (n - j - l)

/-- **Banded approximate quantum Fourier transform circuit on $n$ qubits.** For natural numbers $n$
and $k_{\max}$, take the exact circuit for the $2^n$-point quantum Fourier transform on $n$ qubits
(`qftGates n`: Hadamard gates and controlled gates $R_k = \operatorname{diag}(1, e^{2\pi i/2^k})$,
then swaps reversing the qubit order). The banded circuit removes its controlled gates $R_k$ with
$k > k_{\max}$ and keeps the other gates in order.

Source: introduced here, for the approximate quantum Fourier transform in Section 2.5 of
S. Beauregard, *Circuit for Shor's algorithm using $2n + 3$ qubits*, arXiv:quant-ph/0205095v3
(2003), which is described there as the exact transform with its phase shifts $R_k$ for $k$ above a
threshold $k_{\max}$ ignored, and for the approximate quantum Fourier transform of degree $m$ in
Section 3 of A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä, *Approximate quantum Fourier
transform and decoherence*, arXiv:quant-ph/9601018v1 (1996), which is described there as the
network of the exact transform without its two-qubit phase gates between qubits far apart in the
register. -/
def qftBandedGates (n kmax : ℕ) : List QFTGate :=
  (qftGates n).filter fun g =>
    match g with
    | .controlledR _ _ k => decide (k ≤ kmax)
    | _ => true

/-! ## Phases as products over bits -/

private theorem qBit_zero_val (y : ℕ) : (qBit 0 y).val = y % 2 := by
  simp [qBit]

private theorem qBit_succ (l y : ℕ) : qBit (l + 1) y = qBit l (y / 2) := by
  apply Fin.ext
  simp only [qBit, pow_succ, Nat.div_div_eq_div_mul, mul_comm]

/-- `exp (2πi m) = 1` for a natural number `m`. -/
private theorem exp_two_pi_I_natCast (m : ℕ) : Complex.exp (2 * Real.pi * Complex.I * m) = 1 := by
  rw [show 2 * (Real.pi : ℂ) * Complex.I * m = m * (2 * Real.pi * Complex.I) by ring]
  exact Complex.exp_nat_mul_two_pi_mul_I m

/-- The phase `e^{2πi c y / 2^m}` is the product of the phases `e^{2πi c / 2^{m - l}}` over the
bits `l < m` of `y` that are `1`. -/
private theorem exp_eq_prod_qBit (c : ℕ) (m : ℕ) : ∀ y : ℕ,
    Complex.exp (2 * Real.pi * Complex.I * c * y / 2 ^ m) =
      ∏ l : Fin m, if qBit l y = 1 then
        Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (m - l.val)) else 1 := by
  induction m with
  | zero =>
    intro y
    simp only [pow_zero, div_one, Finset.univ_eq_empty, Finset.prod_empty]
    rw [show 2 * (Real.pi : ℂ) * Complex.I * c * y = 2 * Real.pi * Complex.I * ((c * y : ℕ) : ℂ)
      by push_cast; ring]
    exact exp_two_pi_I_natCast _
  | succ m ih =>
    intro y
    rw [Fin.prod_univ_succ]
    have hrest : (∏ l : Fin m, if qBit (l.succ : Fin (m + 1)).val y = 1 then
          Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (m + 1 - (l.succ : Fin (m + 1)).val))
          else 1) =
        ∏ l : Fin m, if qBit l.val (y / 2) = 1 then
          Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (m - l.val)) else 1 := by
      refine Finset.prod_congr rfl fun l _ => ?_
      have h1 : qBit (l.succ : Fin (m + 1)).val y = qBit l.val (y / 2) := by
        rw [Fin.val_succ, qBit_succ]
      have h2 : m + 1 - (l.succ : Fin (m + 1)).val = m - l.val := by
        rw [Fin.val_succ]
        omega
      rw [h1, h2]
    have hzero : (if qBit ((0 : Fin (m + 1)) : ℕ) y = 1 then
          Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (m + 1 - ((0 : Fin (m + 1)) : ℕ)))
          else 1) =
        Complex.exp (2 * Real.pi * Complex.I * c * ((y % 2 : ℕ) : ℂ) / 2 ^ (m + 1)) := by
      have h0 : ((0 : Fin (m + 1)) : ℕ) = 0 := rfl
      rw [h0, Nat.sub_zero]
      rcases Nat.mod_two_eq_zero_or_one y with hy0 | hy1
      · have hq : qBit 0 y ≠ 1 := by
          intro h
          have := congrArg Fin.val h
          rw [qBit_zero_val, hy0] at this
          exact absurd this (by norm_num)
        rw [ite_eq_right hq, hy0]
        simp
      · have hq : qBit 0 y = 1 := by
          apply Fin.ext
          rw [qBit_zero_val, hy1]
          rfl
        rw [ite_eq_left hq, hy1]
        congr 1
        push_cast
        ring
    rw [hrest, ← ih (y / 2), hzero, ← Complex.exp_add]
    have hy : (y : ℂ) = 2 * ((y / 2 : ℕ) : ℂ) + ((y % 2 : ℕ) : ℂ) := by
      exact_mod_cast (Nat.div_add_mod y 2).symm
    congr 1
    rw [hy, pow_succ]
    field_simp
    ring

/-! ## The exact adder -/

/-- A diagonal single-qubit gate on qubit `p < n` is the diagonal matrix reading qubit `p`. -/
private theorem singleQubitGate_diagonal {n p : ℕ} (hp : p < n) (d : Fin 2 → ℂ) :
    singleQubitGate n p (Matrix.diagonal d) = Matrix.diagonal fun s => d (qBit p s.val) := by
  ext s t
  simp only [singleQubitGate, Matrix.of_apply, Matrix.diagonal_apply]
  by_cases hst : s = t
  · subst hst
    simp
  · rw [ite_eq_right hst]
    by_cases hagree : ∀ k : Fin n, k.val ≠ p → qBit k.val s.val = qBit k.val t.val
    · rw [ite_eq_left hagree]
      have hp' : qBit p s.val ≠ qBit p t.val := by
        intro hpq
        apply hst
        apply fin_eq_of_qBit_eq
        intro k hk
        by_cases hkp : k = p
        · subst hkp
          exact hpq
        · exact hagree ⟨k, hk⟩ hkp
      rw [ite_eq_right hp']
    · rw [ite_eq_right hagree]

/-- A list product of diagonal matrices is the diagonal matrix of the pointwise products. -/
private theorem list_prod_diagonal {ι : Type*} [Fintype ι] [DecidableEq ι] {m : ℕ}
    (d : Fin m → ι → ℂ) :
    (List.ofFn fun j => Matrix.diagonal (d j)).prod = Matrix.diagonal fun s => ∏ j, d j s := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.ofFn_succ, List.prod_cons, ih (fun j => d j.succ), Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [Fin.prod_univ_succ]

/-- The Draper phase layer is the diagonal matrix with entry `e^{2πi c y / 2^n}` at `|y⟩`. -/
private theorem draperPhaseLayer_eq_diagonal (n c : ℕ) :
    draperPhaseLayer n c = Matrix.diagonal fun y : Fin (2 ^ n) =>
      Complex.exp (2 * Real.pi * Complex.I * c * y.val / 2 ^ n) := by
  unfold draperPhaseLayer
  have hfac : ∀ j : Fin n, singleQubitGate n j
      (Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (n - j.val))]) =
      Matrix.diagonal fun s : Fin (2 ^ n) => if qBit j.val s.val = 1 then
        Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (n - j.val)) else 1 := by
    intro j
    rw [singleQubitGate_diagonal j.isLt]
    congr 1
    funext s
    rcases Fin.exists_fin_two.mp ⟨qBit j.val s.val, rfl⟩ with h | h <;> rw [h] <;> simp
  simp only [hfac]
  rw [list_prod_diagonal]
  congr 1
  funext y
  rw [exp_eq_prod_qBit c n y.val]

/-- The phase `e^{2πi x y / q}` depends on `x` only modulo `q`. -/
private theorem exp_mod_eq (q x y : ℕ) (hq : 0 < q) :
    Complex.exp (2 * Real.pi * Complex.I * ((x % q : ℕ) : ℂ) * y / q) =
      Complex.exp (2 * Real.pi * Complex.I * x * y / q) := by
  have hx : (x : ℂ) = ((x % q : ℕ) : ℂ) + q * ((x / q : ℕ) : ℂ) := by
    exact_mod_cast (Nat.mod_add_div x q).symm
  have hq' : (q : ℂ) ≠ 0 := by exact_mod_cast hq.ne'
  rw [hx]
  have : 2 * (Real.pi : ℂ) * Complex.I * (((x % q : ℕ) : ℂ) + q * ((x / q : ℕ) : ℂ)) * y / q =
      2 * Real.pi * Complex.I * ((x % q : ℕ) : ℂ) * y / q +
        2 * Real.pi * Complex.I * (((x / q) * y : ℕ) : ℂ) := by
    push_cast
    field_simp
  rw [this, Complex.exp_add, exp_two_pi_I_natCast, mul_one]

/-- Conjugating the diagonal phase `e^{2πi c y / 2^n}` by the quantum Fourier transform adds `c`
to a basis state modulo `2^n`. -/
private theorem qft_conj_phase_single (n c : ℕ) (b : Fin (2 ^ n)) :
    ((qftMatrix (2 ^ n))ᴴ * (Matrix.diagonal fun y : Fin (2 ^ n) =>
        Complex.exp (2 * Real.pi * Complex.I * c * y.val / 2 ^ n)) * qftMatrix (2 ^ n)) *ᵥ
      Pi.single b 1 =
      Pi.single ⟨(b.val + c) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ 1 := by
  set b' : Fin (2 ^ n) := ⟨(b.val + c) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩
  have hshift : (Matrix.diagonal fun y : Fin (2 ^ n) =>
      Complex.exp (2 * Real.pi * Complex.I * c * y.val / 2 ^ n)) *ᵥ
        (qftMatrix (2 ^ n) *ᵥ Pi.single b 1) = qftMatrix (2 ^ n) *ᵥ Pi.single b' 1 := by
    funext y
    rw [Matrix.mulVec_diagonal, Matrix.mulVec_single_one, Matrix.mulVec_single_one,
      Matrix.col_apply, Matrix.col_apply, qftMatrix_apply, qftMatrix_apply]
    have hpos : 0 < 2 ^ n := Nat.two_pow_pos n
    have h := exp_mod_eq (2 ^ n) (b.val + c) y.val hpos
    simp only [Nat.cast_pow, Nat.cast_ofNat] at h
    simp only [b', Nat.cast_pow, Nat.cast_ofNat]
    rw [mul_left_comm, ← Complex.exp_add]
    congr 1
    rw [show 2 * (Real.pi : ℂ) * Complex.I * (y.val : ℂ) * (((b.val + c) % 2 ^ n : ℕ) : ℂ) /
        2 ^ n = 2 * Real.pi * Complex.I * (((b.val + c) % 2 ^ n : ℕ) : ℂ) * (y.val : ℂ) / 2 ^ n
        by ring, h]
    congr 1
    push_cast
    ring
  have hunit : (qftMatrix (2 ^ n))ᴴ * qftMatrix (2 ^ n) = 1 := by
    have := (Matrix.mem_unitaryGroup_iff' (A := qftMatrix (2 ^ n))).mp
      (qftMatrix_mem_unitaryGroup (2 ^ n))
    rwa [Matrix.star_eq_conjTranspose] at this
  rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hshift, Matrix.mulVec_mulVec, hunit,
    Matrix.one_mulVec]

-- Draper's adder of a constant.
private theorem draper_add_const (n c : ℕ) (b : Fin (2 ^ n)) :
    ((qftMatrix (2 ^ n))ᴴ * draperPhaseLayer n c * qftMatrix (2 ^ n)) *ᵥ Pi.single b 1 =
      Pi.single ⟨(b.val + c) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ 1 := by
  rw [draperPhaseLayer_eq_diagonal]
  exact qft_conj_phase_single n c b

/-! ## Phases as products of rotations `R_k` -/

private theorem list_prod_diagonal_one (L : List ℕ) (z : ℕ → ℂ) :
    (L.map fun l => Matrix.diagonal ![(1 : ℂ), z l]).prod =
      Matrix.diagonal ![1, (L.map z).prod] := by
  induction L with
  | nil =>
    simp only [List.map_nil, List.prod_nil]
    rw [← Matrix.diagonal_one]
    congr 1
    funext i
    fin_cases i <;> rfl
  | cons a L ih =>
    simp only [List.map_cons, List.prod_cons, ih, Matrix.diagonal_mul_diagonal]
    congr 1
    funext i
    fin_cases i <;> simp

private theorem list_range_map_prod (m : ℕ) (f : ℕ → ℂ) :
    ((List.range m).map f).prod = ∏ l : Fin m, f l := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.prod_append, ih, Fin.prod_univ_castSucc]
    simp

private theorem list_filter_map_prod (m : ℕ) (p : ℕ → Prop) [DecidablePred p] (f : ℕ → ℂ) :
    (((List.range m).filter fun l => decide (p l)).map f).prod =
      ∏ l : Fin m, if p l then f l else 1 := by
  rw [← list_range_map_prod m (fun l => if p l then f l else 1)]
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.filter_append, List.map_append, List.prod_append, ih,
      List.map_append, List.prod_append]
    by_cases hm : p m <;> simp [hm]

/-- The phase gate `diag(1, e^{2πi c / 2^m})` is the product of the gates
`diag(1, e^{2πi / 2^{m - l}})` over the bits `l < m` of `c` that are `1`. -/
private theorem diagonal_phase_eq_prod (c m : ℕ) :
    Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ m)] =
      (((List.range m).filter fun l => decide (qBit l c = 1)).map fun l =>
        Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I / 2 ^ (m - l))]).prod := by
  rw [list_prod_diagonal_one, list_filter_map_prod]
  have h := exp_eq_prod_qBit 1 m c
  simp only [Nat.cast_one, mul_one] at h
  rw [show 2 * (Real.pi : ℂ) * Complex.I * c / 2 ^ m = 2 * Real.pi * Complex.I * c / 2 ^ m
    from rfl]
  rw [show (2 * (Real.pi : ℂ) * Complex.I * c / 2 ^ m) = 2 * Real.pi * Complex.I * (c : ℂ) / 2 ^ m
    from rfl, h]

/-! ## The adder of two registers -/

/-- The phase of a controlled rotation at a basis state, and `1` for the other gates. -/
private noncomputable def gatePhase (N : ℕ) (s : Fin (2 ^ N)) : QFTGate → ℂ
  | .controlledR c t k =>
    if qBit c s.val = 1 ∧ qBit t s.val = 1 then Complex.exp (2 * Real.pi * Complex.I / 2 ^ k)
    else 1
  | _ => 1

private theorem qftCircuitMatrix_singleton (N : ℕ) (g : QFTGate) :
    qftCircuitMatrix N [g] = qftGateMatrix N g := by
  simp [qftCircuitMatrix]

/-- A circuit of controlled rotations is the diagonal matrix of the products of their phases. -/
private theorem qftCircuitMatrix_eq_diagonal_of_controlledR (N : ℕ) :
    ∀ gs : List QFTGate, (∀ g ∈ gs, ∃ c t k, g = .controlledR c t k) →
      qftCircuitMatrix N gs = Matrix.diagonal fun s => (gs.map (gatePhase N s)).prod := by
  intro gs
  induction gs with
  | nil =>
    intro _
    simp [qftCircuitMatrix]
  | cons g gs ih =>
    intro hgs
    obtain ⟨c, t, k, rfl⟩ := hgs _ List.mem_cons_self
    rw [show QFTGate.controlledR c t k :: gs = [QFTGate.controlledR c t k] ++ gs from rfl,
      qftCircuitMatrix_append, qftCircuitMatrix_singleton,
      ih fun g hg => hgs g (List.mem_cons_of_mem _ hg)]
    simp only [qftGateMatrix, controlledR, controlledPhase, Matrix.diagonal_mul_diagonal]
    congr 1
    funext s
    rw [List.map_append, List.prod_append, List.map_singleton, List.prod_singleton, mul_comm]
    rfl

private theorem prod_map_flatMap {α : Type*} (L : List ℕ) (F : ℕ → List α) (f : α → ℂ) :
    ((L.flatMap F).map f).prod = (L.map fun j => ((F j).map f).prod).prod := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

/-- The controlled rotations of the two-register adder multiply to the diagonal matrix with entry
`e^{2πi a y / 2^n}` at the basis state with first register `a` and second register `y`. -/
private theorem qftCircuitMatrix_draperRegisterGates (n : ℕ) (a y : Fin (2 ^ n)) :
    qftCircuitMatrix (n + n) (draperRegisterGates n) (qubitSplit n n (a, y))
        (qubitSplit n n (a, y)) =
      Complex.exp (2 * Real.pi * Complex.I * a.val * y.val / 2 ^ n) := by
  rw [qftCircuitMatrix_eq_diagonal_of_controlledR]
  · rw [Matrix.diagonal_apply_eq, draperRegisterGates, prod_map_flatMap,
      exp_eq_prod_qBit a.val n y.val, ← list_range_map_prod n (fun j => if qBit j y.val = 1 then
        Complex.exp (2 * Real.pi * Complex.I * a.val / 2 ^ (n - j)) else 1)]
    congr 1
    refine List.map_congr_left fun j hj => ?_
    have hjn : j < n := List.mem_range.mp hj
    rw [List.map_map]
    have hterm : ∀ l ∈ List.range (n - j),
        (gatePhase (n + n) (qubitSplit n n (a, y)) ∘ fun l =>
          QFTGate.controlledR l (n + j) (n - j - l)) l =
        if qBit j y.val = 1 then
          (if qBit l a.val = 1 then Complex.exp (2 * Real.pi * Complex.I / 2 ^ (n - j - l)) else 1)
        else 1 := by
      intro l hl
      have hl' : l < n - j := List.mem_range.mp hl
      have hln : l < n := by omega
      simp only [Function.comp_apply, gatePhase, qBit_qubitSplit, ite_eq_left hln,
        show ¬ (n + j < n) by omega, ite_false, show n + j - n = j by omega]
      by_cases hyj : qBit j y.val = 1 <;> by_cases hal : qBit l a.val = 1 <;> simp [hyj, hal]
    rw [List.map_congr_left hterm]
    by_cases hyj : qBit j y.val = 1
    · simp only [hyj, ite_true]
      have h := exp_eq_prod_qBit 1 (n - j) a.val
      simp only [Nat.cast_one, mul_one] at h
      rw [list_range_map_prod, ← h]
    · simp only [hyj, ite_false]
      rw [list_range_map_prod]
      simp
  · intro g hg
    simp only [draperRegisterGates, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨j, _, l, _, rfl⟩ := hg
    exact ⟨l, n + j, n - j - l, rfl⟩

private theorem qftCircuitMatrix_draperRegisterGates_offdiag (n : ℕ) (u v : Fin (2 ^ (n + n)))
    (huv : u ≠ v) : qftCircuitMatrix (n + n) (draperRegisterGates n) u v = 0 := by
  rw [qftCircuitMatrix_eq_diagonal_of_controlledR]
  · exact Matrix.diagonal_apply_ne _ huv
  · intro g hg
    simp only [draperRegisterGates, List.mem_flatMap, List.mem_map] at hg
    obtain ⟨j, _, l, _, rfl⟩ := hg
    exact ⟨l, n + j, n - j - l, rfl⟩

/-- A reindexed Kronecker product acts componentwise on `tensorProd` states. -/
private theorem reindex_kronecker_mulVec_tensorProd {v m : ℕ}
    (A : Matrix (Fin (2 ^ v)) (Fin (2 ^ v)) ℂ) (B : Matrix (Fin (2 ^ m)) (Fin (2 ^ m)) ℂ)
    (φ : Fin (2 ^ v) → ℂ) (χ : Fin (2 ^ m) → ℂ) :
    Matrix.reindex (qubitSplit v m) (qubitSplit v m) (A ⊗ₖ B) *ᵥ tensorProd φ χ =
      tensorProd (A *ᵥ φ) (B *ᵥ χ) := by
  funext u
  obtain ⟨⟨a, x⟩, rfl⟩ := (qubitSplit v m).surjective u
  rw [tensorProd_qubitSplit, Matrix.mulVec, dotProduct, ← Equiv.sum_comp (qubitSplit v m),
    Fintype.sum_prod_type]
  simp only [Matrix.reindex_apply, Matrix.submatrix_apply, Equiv.symm_apply_apply,
    Matrix.kronecker_apply, tensorProd_qubitSplit, Matrix.mulVec, dotProduct]
  rw [Finset.sum_mul]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun y _ => by ring

private theorem single_qubitSplit {v m : ℕ} (a : Fin (2 ^ v)) (b : Fin (2 ^ m)) :
    (Pi.single (qubitSplit v m (a, b)) 1 : Fin (2 ^ (v + m)) → ℂ) =
      tensorProd (Pi.single a 1) (Pi.single b 1) := by
  funext u
  obtain ⟨⟨a', b'⟩, rfl⟩ := (qubitSplit v m).surjective u
  rw [tensorProd_qubitSplit]
  by_cases ha : a' = a <;> by_cases hb : b' = b
  · subst ha hb
    simp
  · have : qubitSplit v m (a', b') ≠ qubitSplit v m (a, b) := by
      intro h
      exact hb (congrArg Prod.snd ((qubitSplit v m).injective h))
    simp [Pi.single_apply, this, hb]
  · have : qubitSplit v m (a', b') ≠ qubitSplit v m (a, b) := by
      intro h
      exact ha (congrArg Prod.fst ((qubitSplit v m).injective h))
    simp [Pi.single_apply, this, ha]
  · have : qubitSplit v m (a', b') ≠ qubitSplit v m (a, b) := by
      intro h
      exact ha (congrArg Prod.fst ((qubitSplit v m).injective h))
    simp [Pi.single_apply, this, ha]

/-- The register adder's controlled rotations act on `|a⟩ ⊗ χ` as the phase `e^{2πi a y / 2^n}`
on the second register. -/
private theorem draperRegister_mulVec_tensorProd (n : ℕ) (a : Fin (2 ^ n))
    (χ : Fin (2 ^ n) → ℂ) :
    qftCircuitMatrix (n + n) (draperRegisterGates n) *ᵥ tensorProd (Pi.single a 1) χ =
      tensorProd (Pi.single a 1) ((Matrix.diagonal fun y : Fin (2 ^ n) =>
        Complex.exp (2 * Real.pi * Complex.I * a.val * y.val / 2 ^ n)) *ᵥ χ) := by
  funext u
  obtain ⟨⟨a', y⟩, rfl⟩ := (qubitSplit n n).surjective u
  rw [tensorProd_qubitSplit, Matrix.mulVec, dotProduct,
    Finset.sum_eq_single (qubitSplit n n (a', y))]
  · rw [qftCircuitMatrix_draperRegisterGates, tensorProd_qubitSplit, Matrix.mulVec_diagonal]
    by_cases ha : a' = a
    · subst ha
      simp
    · simp [ha]
  · intro w _ hw
    rw [qftCircuitMatrix_draperRegisterGates_offdiag n _ _ (Ne.symm hw), zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

-- Draper's adder of two registers.
private theorem draper_add_registers (n : ℕ) (a b : Fin (2 ^ n)) :
    ((Matrix.reindex (qubitSplit n n) (qubitSplit n n) (1 ⊗ₖ qftMatrix (2 ^ n)))ᴴ *
        qftCircuitMatrix (n + n) (draperRegisterGates n) *
        Matrix.reindex (qubitSplit n n) (qubitSplit n n) (1 ⊗ₖ qftMatrix (2 ^ n))) *ᵥ
      Pi.single (qubitSplit n n (a, b)) 1 =
    Pi.single (qubitSplit n n (a, ⟨(a.val + b.val) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩))
      1 := by
  rw [Matrix.conjTranspose_reindex, Matrix.conjTranspose_kronecker, Matrix.conjTranspose_one,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, single_qubitSplit,
    reindex_kronecker_mulVec_tensorProd, Matrix.one_mulVec, draperRegister_mulVec_tensorProd,
    reindex_kronecker_mulVec_tensorProd, Matrix.one_mulVec, Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec, qft_conj_phase_single, single_qubitSplit]
  congr 3
  rw [add_comm]

/-! ## The banded approximate transform -/

/-- Whether a gate survives the band `kmax`: every gate but a controlled rotation `R_k` with
`k > kmax`. -/
private def inBand (kmax : ℕ) : QFTGate → Bool
  | .controlledR _ _ k => decide (k ≤ kmax)
  | _ => true

private theorem qftBandedGates_eq (n kmax : ℕ) :
    qftBandedGates n kmax = (qftGates n).filter (inBand kmax) := by
  unfold qftBandedGates
  congr 1

/-- The matrix of a gate list is the reversed product of its gate matrices. -/
private theorem qftCircuitMatrix_eq_reverse_prod (n : ℕ) (gs : List QFTGate) :
    qftCircuitMatrix n gs = ((gs.map (qftGateMatrix n)).reverse).prod := by
  have hmap : List.ofFn (fun i : Fin gs.length => qftGateMatrix n gs[i]) =
      gs.map (qftGateMatrix n) := List.ofFn_getElem_eq_map gs (qftGateMatrix n)
  rw [qftCircuitMatrix_eq_circuitProd, circuitProd, hmap]

private theorem reverse_prod_map_ite {α M : Type*} [Monoid M] (p : α → Bool) (f : α → M)
    (L : List α) :
    ((L.map fun g => if p g then f g else 1).reverse).prod =
      (((L.filter p).map f).reverse).prod := by
  induction L with
  | nil => simp
  | cons a L ih =>
    by_cases ha : p a = true
    · simp [ha, ih]
    · simp [ha, ih]

/-- Dropping gates from a circuit of well-formed gates costs at most the sum of the distances of the
dropped gate matrices from the identity, in operator norm. -/
private theorem norm_qftCircuitMatrix_filter_sub_le (n : ℕ) (p : QFTGate → Bool)
    (gs : List QFTGate) (hgs : ∀ g ∈ gs, QFTGateWellFormed n g) :
    ‖qftCircuitMatrix n (gs.filter p) - qftCircuitMatrix n gs‖ ≤
      (gs.map fun g => if p g then 0 else ‖qftGateMatrix n g - 1‖).sum := by
  set V : Fin gs.length → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ :=
    fun i => if p gs[i] then qftGateMatrix n gs[i] else 1
  set U : Fin gs.length → Matrix (Fin (2 ^ n)) (Fin (2 ^ n)) ℂ := fun i => qftGateMatrix n gs[i]
  have hV : circuitProd V = qftCircuitMatrix n (gs.filter p) := by
    have hmap : List.ofFn V = gs.map (fun g => if p g then qftGateMatrix n g else 1) :=
      List.ofFn_getElem_eq_map gs (fun g => if p g then qftGateMatrix n g else 1)
    rw [circuitProd, qftCircuitMatrix_eq_reverse_prod, hmap, reverse_prod_map_ite]
  have hU : circuitProd U = qftCircuitMatrix n gs := (qftCircuitMatrix_eq_circuitProd n gs).symm
  have hUmem : ∀ i, U i ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ :=
    fun i => qftGateMatrix_mem_unitaryGroup (hgs _ (List.getElem_mem _))
  have hVmem : ∀ i, V i ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
    intro i
    simp only [V]
    split_ifs
    · exact hUmem i
    · exact Submonoid.one_mem _
  have h := norm_circuit_sub_le V U hVmem hUmem
    (fun i => if p gs[i] then 0 else ‖qftGateMatrix n gs[i] - 1‖) (by
      intro i
      simp only [V, U]
      split_ifs
      · simp
      · rw [norm_sub_rev])
  rw [hV, hU] at h
  refine h.trans (le_of_eq ?_)
  rw [← List.sum_ofFn]
  congr 1
  exact List.ofFn_getElem_eq_map gs (fun g => if p g then 0 else ‖qftGateMatrix n g - 1‖)

/-- A controlled rotation `R_k` is within `2π / 2^k` of the identity in operator norm. -/
private theorem norm_controlledR_sub_one_le (n c t k : ℕ) :
    ‖controlledR n c t k - 1‖ ≤ 2 * Real.pi / 2 ^ k := by
  rw [controlledR, controlledPhase, ← Matrix.diagonal_one, Matrix.diagonal_sub,
    Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg (by positivity)).mpr fun s => ?_
  split_ifs
  · have h := Real.norm_exp_I_mul_ofReal_sub_one_le (x := 2 * Real.pi / 2 ^ k)
    rw [show 2 * (Real.pi : ℂ) * Complex.I / 2 ^ k =
        Complex.I * ((2 * Real.pi / 2 ^ k : ℝ) : ℂ) by push_cast; ring]
    refine h.trans (le_of_eq ?_)
    rw [Real.norm_of_nonneg (by positivity)]
  · simp only [sub_self, norm_zero]
    positivity

/-- The weight of a gate dropped from the band `kmax`: `2π / 2^k` for a controlled rotation `R_k`
with `k > kmax`, and `0` otherwise. -/
private noncomputable def dropWeight (kmax : ℕ) : QFTGate → ℝ
  | .controlledR _ _ k => if k ≤ kmax then 0 else 2 * Real.pi / 2 ^ k
  | _ => 0

private theorem dropCost_le_dropWeight (n kmax : ℕ) (g : QFTGate) :
    (if inBand kmax g then 0 else ‖qftGateMatrix n g - 1‖) ≤ dropWeight kmax g := by
  cases g with
  | hadamard p => simp [inBand, dropWeight]
  | swap i j => simp [inBand, dropWeight]
  | controlledR c t k =>
    simp only [inBand, dropWeight, decide_eq_true_eq, qftGateMatrix]
    split_ifs
    · exact le_refl 0
    · exact norm_controlledR_sub_one_le n c t k

private theorem list_sum_le_of_le {α : Type*} (L : List α) (f g : α → ℝ) (h : ∀ x, f x ≤ g x) :
    (L.map f).sum ≤ (L.map g).sum := by
  induction L with
  | nil => simp
  | cons a L ih =>
    simp only [List.map_cons, List.sum_cons]
    exact add_le_add (h a) ih

private theorem sum_map_flatMap {α : Type*} (L : List ℕ) (F : ℕ → List α) (f : α → ℝ) :
    ((L.flatMap F).map f).sum = (L.map fun j => ((F j).map f).sum).sum := by
  induction L with
  | nil => simp
  | cons a L ih => simp [List.flatMap_cons, ih]

private theorem list_range_map_sum {M : Type*} [AddCommMonoid M] (m : ℕ) (f : ℕ → M) :
    ((List.range m).map f).sum = ∑ i ∈ Finset.range m, f i := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [List.range_succ, List.map_append, List.sum_append, ih, Finset.sum_range_succ]
    simp

/-- The dropped weights of one stage, with slack:
`∑_{i < p} [i + 2 > kmax] 2^{-(i + 2)} + 2^{-max(kmax, p + 1)} ≤ 2^{-kmax}`. -/
private theorem band_tail_le (kmax : ℕ) : ∀ p : ℕ,
    (∑ i ∈ Finset.range p, if i + 2 ≤ kmax then (0 : ℝ) else (1 / 2) ^ (i + 2)) +
      (1 / 2 : ℝ) ^ max kmax (p + 1) ≤ (1 / 2) ^ kmax := by
  intro p
  induction p with
  | zero =>
    simp only [Finset.range_zero, Finset.sum_empty, zero_add]
    exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (le_max_left _ _)
  | succ p ih =>
    rw [Finset.sum_range_succ]
    by_cases hp : p + 2 ≤ kmax
    · rw [ite_eq_left hp, add_zero, show max kmax (p + 1 + 1) = kmax by omega]
      rwa [show max kmax (p + 1) = kmax by omega] at ih
    · rw [ite_eq_right hp, show max kmax (p + 1 + 1) = p + 2 by omega]
      rw [show max kmax (p + 1) = p + 1 by omega] at ih
      have h2 : (1 / 2 : ℝ) ^ (p + 2) + (1 / 2) ^ (p + 2) = (1 / 2) ^ (p + 1) := by
        rw [pow_succ (1 / 2 : ℝ) (p + 1)]
        ring
      linarith

/-- The dropped weights of the stage at qubit `p` sum to at most `2π / 2^kmax`. -/
private theorem stage_dropWeight_le (kmax p : ℕ) :
    ((qftStage p).map (dropWeight kmax)).sum ≤ 2 * Real.pi / 2 ^ kmax := by
  simp only [qftStage, List.map_cons, List.sum_cons, List.map_map, List.map_reverse,
    List.sum_reverse]
  have hfirst : dropWeight kmax (QFTGate.hadamard p) = 0 := rfl
  rw [hfirst, zero_add, list_range_map_sum]
  have hterm : ∀ m ∈ Finset.range p, (dropWeight kmax ∘ fun m => QFTGate.controlledR m p
      (p + 1 - m)) m =
      2 * Real.pi * (fun i => if i + 2 ≤ kmax then (0 : ℝ) else (1 / 2) ^ (i + 2)) (p - 1 - m) := by
    intro m hm
    have hm' : m < p := Finset.mem_range.mp hm
    simp only [Function.comp_apply, dropWeight, show p - 1 - m + 2 = p + 1 - m by omega]
    split_ifs
    · simp
    · rw [one_div_pow, mul_one_div]
  rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum,
    Finset.sum_range_reflect (fun i => if i + 2 ≤ kmax then (0 : ℝ) else (1 / 2) ^ (i + 2)) p]
  have hb := band_tail_le kmax p
  have hpos : (0 : ℝ) ≤ (1 / 2) ^ max kmax (p + 1) := by positivity
  have hS : (∑ i ∈ Finset.range p, if i + 2 ≤ kmax then (0 : ℝ) else (1 / 2) ^ (i + 2)) ≤
      (1 / 2) ^ kmax := by linarith
  calc 2 * Real.pi * (∑ i ∈ Finset.range p, if i + 2 ≤ kmax then (0 : ℝ) else (1 / 2) ^ (i + 2))
      ≤ 2 * Real.pi * (1 / 2) ^ kmax := mul_le_mul_of_nonneg_left hS (by positivity)
    _ = 2 * Real.pi / 2 ^ kmax := by rw [one_div_pow, mul_one_div]

-- Error of the banded transform.
private theorem norm_qftBanded_sub_le (n kmax : ℕ) :
    ‖qftCircuitMatrix n (qftBandedGates n kmax) - qftMatrix (2 ^ n)‖ ≤
      2 * Real.pi * n / 2 ^ kmax := by
  rw [qftBandedGates_eq, ← qftCircuitMatrix_qftGates]
  refine (norm_qftCircuitMatrix_filter_sub_le n (inBand kmax) (qftGates n)
    (qftGates_wellFormed n)).trans ?_
  refine (list_sum_le_of_le _ _ _ (dropCost_le_dropWeight n kmax)).trans ?_
  rw [qftGates, List.map_append, List.sum_append]
  have hswap : ((qftSwapGates n).map (dropWeight kmax)).sum = 0 := by
    rw [qftSwapGates, List.map_map]
    apply List.sum_eq_zero
    intro x hx
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    rfl
  rw [hswap, add_zero, qftRotationGates, sum_map_flatMap, List.map_reverse, List.sum_reverse,
    list_range_map_sum]
  calc (∑ p ∈ Finset.range n, ((qftStage p).map (dropWeight kmax)).sum)
      ≤ ∑ _p ∈ Finset.range n, 2 * Real.pi / 2 ^ kmax :=
        Finset.sum_le_sum fun p _ => stage_dropWeight_le kmax p
    _ = 2 * Real.pi * n / 2 ^ kmax := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring

/-- At most `kmax` of the rotations `R_{p + 1 - m}`, `m < p`, of a stage have `p + 1 - m ≤ kmax`. -/
private theorem range_filter_length_le (kmax p : ℕ) :
    ((List.range p).filter fun m => decide (p + 1 - m ≤ kmax)).length ≤ kmax := by
  have hnd : ((List.range p).filter fun m => decide (p + 1 - m ≤ kmax)).Nodup :=
    List.nodup_range.filter _
  rw [← List.toFinset_card_of_nodup hnd]
  calc (((List.range p).filter fun m => decide (p + 1 - m ≤ kmax)).toFinset).card
      ≤ (Finset.Ico (p + 1 - kmax) p).card := by
        apply Finset.card_le_card
        intro m hm
        rw [List.mem_toFinset, List.mem_filter, List.mem_range, decide_eq_true_eq] at hm
        rw [Finset.mem_Ico]
        omega
    _ ≤ kmax := by
        rw [Nat.card_Ico]
        omega

/-- A stage of the banded transform has at most `kmax + 1` gates. -/
private theorem stage_filter_length_le (kmax p : ℕ) :
    ((qftStage p).filter (inBand kmax)).length ≤ kmax + 1 := by
  rw [qftStage, List.filter_cons_of_pos (by rfl), List.length_cons, List.filter_map,
    List.length_map, List.filter_reverse, List.length_reverse]
  have hpred : (inBand kmax ∘ fun m => QFTGate.controlledR m p (p + 1 - m)) =
      fun m => decide (p + 1 - m ≤ kmax) := rfl
  rw [hpred]
  have := range_filter_length_le kmax p
  omega

-- Gate count of the banded transform.
private theorem qftBandedGates_length_le (n kmax : ℕ) :
    (qftBandedGates n kmax).length ≤ n * (kmax + 1) + n / 2 := by
  rw [qftBandedGates_eq, qftGates, List.filter_append, List.length_append]
  have hswap : ((qftSwapGates n).filter (inBand kmax)).length ≤ n / 2 :=
    (List.length_filter_le _ _).trans (qftSwapGates_length n).le
  have hrot : ((qftRotationGates n).filter (inBand kmax)).length ≤ n * (kmax + 1) := by
    rw [qftRotationGates, List.filter_flatMap, List.length_flatMap, List.map_reverse,
      List.sum_reverse]
    calc ((List.range n).map fun p => ((qftStage p).filter (inBand kmax)).length).sum
        ≤ ((List.range n).map fun _ => kmax + 1).sum := by
          apply List.sum_le_sum
          intro p _
          exact stage_filter_length_le kmax p
      _ = n * (kmax + 1) := by simp
  omega

/-- Some cutoff `kmax` with `2^kmax ≤ max 1 (16 n / ε)` makes `2π n / 2^kmax ≤ ε`. -/
private theorem exists_kmax (n : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ kmax : ℕ, (2 : ℝ) ^ kmax ≤ max 1 (16 * n / ε) ∧ 2 * Real.pi * n / 2 ^ kmax ≤ ε := by
  rcases Nat.eq_zero_or_pos n with hn | hn
  · refine ⟨0, by simp, ?_⟩
    subst hn
    simpa using hε.le
  · have hnR : (0 : ℝ) < n := by exact_mod_cast hn
    set x := 2 * Real.pi * n / ε with hx
    have hxpos : 0 < x := by positivity
    have hk : Real.logb 2 x ≤ ⌈Real.logb 2 x⌉₊ := Nat.le_ceil _
    refine ⟨⌈Real.logb 2 x⌉₊, ?_, ?_⟩
    · by_cases hl : Real.logb 2 x ≤ 0
      · rw [Nat.ceil_eq_zero.mpr hl]
        simp
      · have hl' : 0 < Real.logb 2 x := not_le.mp hl
        have hceil : (⌈Real.logb 2 x⌉₊ : ℝ) < Real.logb 2 x + 1 := Nat.ceil_lt_add_one hl'.le
        have hpow : (2 : ℝ) ^ (⌈Real.logb 2 x⌉₊ : ℝ) ≤ 2 ^ (Real.logb 2 x + 1) :=
          Real.rpow_le_rpow_of_exponent_le (by norm_num) hceil.le
        rw [Real.rpow_natCast, Real.rpow_add (by norm_num), Real.rpow_logb (by norm_num)
          (by norm_num) hxpos, Real.rpow_one] at hpow
        apply le_max_of_le_right
        have hx16 : x * 2 ≤ 16 * n / ε := by
          rw [hx, div_mul_eq_mul_div, div_le_div_iff_of_pos_right hε]
          nlinarith [Real.pi_le_four]
        linarith
    · have h2k : x ≤ 2 ^ ⌈Real.logb 2 x⌉₊ := by
        have h := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) hk
        rwa [Real.rpow_logb (by norm_num) (by norm_num) hxpos, Real.rpow_natCast] at h
      rw [div_le_iff₀ (by positivity)]
      rw [hx, div_le_iff₀ hε] at h2k
      linarith

/-- The adder of two registers has `n (n + 1) / 2` controlled rotations. -/
private theorem draperRegisterGates_length (n : ℕ) :
    (draperRegisterGates n).length = n * (n + 1) / 2 := by
  rw [draperRegisterGates, List.length_flatMap]
  simp only [List.length_map, List.length_range]
  rw [list_range_map_sum]
  have hreflect : ∑ j ∈ Finset.range n, (n - j) = ∑ j ∈ Finset.range n, (j + 1) := by
    rw [← Finset.sum_range_reflect (fun j => j + 1) n]
    refine Finset.sum_congr rfl fun j hj => ?_
    have := Finset.mem_range.mp hj
    omega
  have hgauss := Finset.sum_range_id_mul_two n
  rw [hreflect, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
  symm
  apply Nat.div_eq_of_eq_mul_left (by norm_num)
  rw [add_mul, hgauss]
  cases n with
  | zero => simp
  | succ m =>
    rw [Nat.add_sub_cancel]
    ring

/-! ## The adder with banded transforms -/

/-- A unitary matrix on a register of qubits has operator norm at most one. -/
private theorem norm_le_one_of_mem_unitaryGroup {N : ℕ}
    {U : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ} (hU : U ∈ Matrix.unitaryGroup (Fin (2 ^ N)) ℂ) :
    ‖U‖ ≤ 1 := by
  have : Nonempty (Fin (2 ^ N)) := ⟨⟨0, Nat.two_pow_pos N⟩⟩
  exact (CStarRing.norm_of_mem_unitary hU).le

/-- The matrix of a list of well-formed gates is unitary. -/
private theorem qftCircuitMatrix_mem_unitaryGroup (n : ℕ) (gs : List QFTGate)
    (hgs : ∀ g ∈ gs, QFTGateWellFormed n g) :
    qftCircuitMatrix n gs ∈ Matrix.unitaryGroup (Fin (2 ^ n)) ℂ := by
  rw [qftCircuitMatrix_eq_reverse_prod]
  refine Submonoid.list_prod_mem _ fun M hM => ?_
  rw [List.mem_reverse, List.mem_map] at hM
  obtain ⟨g, hg, rfl⟩ := hM
  exact qftGateMatrix_mem_unitaryGroup (hgs g hg)

/-- The Draper phase layer has operator norm at most one. -/
private theorem norm_draperPhaseLayer_le_one (n c : ℕ) : ‖draperPhaseLayer n c‖ ≤ 1 := by
  rw [draperPhaseLayer_eq_diagonal, Matrix.l2_opNorm_diagonal]
  refine (pi_norm_le_iff_of_nonneg zero_le_one).mpr fun y => le_of_eq ?_
  rw [show 2 * (Real.pi : ℂ) * Complex.I * c * y.val / 2 ^ n =
      ((2 * Real.pi * c * y.val / 2 ^ n : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I _

/-- Conjugating a matrix of norm at most one by two matrices of norm at most one moves it by at
most twice their distance. -/
private theorem norm_conj_sub_le {N : ℕ} {U V Φ : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ}
    (hU : ‖U‖ ≤ 1) (hV : ‖V‖ ≤ 1) (hΦ : ‖Φ‖ ≤ 1) :
    ‖Uᴴ * Φ * U - Vᴴ * Φ * V‖ ≤ 2 * ‖U - V‖ := by
  have hsplit : Uᴴ * Φ * U - Vᴴ * Φ * V = (U - V)ᴴ * Φ * U + Vᴴ * Φ * (U - V) := by
    rw [Matrix.conjTranspose_sub]
    noncomm_ring
  have h1 : ‖(U - V)ᴴ * Φ * U‖ ≤ ‖U - V‖ := by
    calc ‖(U - V)ᴴ * Φ * U‖ ≤ ‖(U - V)ᴴ‖ * ‖Φ‖ * ‖U‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ ‖U - V‖ * 1 * 1 := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = ‖U - V‖ := by ring
  have h2 : ‖Vᴴ * Φ * (U - V)‖ ≤ ‖U - V‖ := by
    calc ‖Vᴴ * Φ * (U - V)‖ ≤ ‖Vᴴ‖ * ‖Φ‖ * ‖U - V‖ :=
          (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
      _ ≤ 1 * 1 * ‖U - V‖ := by
          rw [Matrix.l2_opNorm_conjTranspose]
          gcongr
      _ = ‖U - V‖ := by ring
  rw [hsplit]
  linarith [norm_add_le ((U - V)ᴴ * Φ * U) (Vᴴ * Φ * (U - V))]

-- Draper's adder with banded transforms.
private theorem norm_draper_banded_sub_le (n kmax c : ℕ) :
    ‖(qftCircuitMatrix n (qftBandedGates n kmax))ᴴ * draperPhaseLayer n c *
          qftCircuitMatrix n (qftBandedGates n kmax) -
        (qftMatrix (2 ^ n))ᴴ * draperPhaseLayer n c * qftMatrix (2 ^ n)‖ ≤
      4 * Real.pi * n / 2 ^ kmax := by
  have hU : ‖qftCircuitMatrix n (qftBandedGates n kmax)‖ ≤ 1 := by
    refine norm_le_one_of_mem_unitaryGroup (qftCircuitMatrix_mem_unitaryGroup n _ fun g hg => ?_)
    rw [qftBandedGates_eq] at hg
    exact qftGates_wellFormed n g (List.mem_of_mem_filter hg)
  have hQ : ‖qftMatrix (2 ^ n)‖ ≤ 1 :=
    norm_le_one_of_mem_unitaryGroup (qftMatrix_mem_unitaryGroup (2 ^ n))
  refine (norm_conj_sub_le hU hQ (norm_draperPhaseLayer_le_one n c)).trans ?_
  have h := norm_qftBanded_sub_le n kmax
  calc 2 * ‖qftCircuitMatrix n (qftBandedGates n kmax) - qftMatrix (2 ^ n)‖
      ≤ 2 * (2 * Real.pi * n / 2 ^ kmax) := by linarith
    _ = 4 * Real.pi * n / 2 ^ kmax := by ring

/-! ## Draper's adder -/

/-- **Draper quantum Fourier-transform adder.** Let $n$ be a natural number and number the qubits
of an $n$-qubit register $0, \dots, n - 1$, qubit $j$ being bit $j$ of the basis index, least
significant first. Let $\mathrm{QFT}$ be the $2^n$-point quantum Fourier transform, which maps
$|b\rangle$ to $2^{-n/2} \sum_{y=0}^{2^n - 1} e^{2\pi i b y / 2^n} |y\rangle$, and
$\mathrm{QFT}^\dagger$ its conjugate transpose. Write
$R_k = \operatorname{diag}(1, e^{2\pi i/2^k})$, and for a natural number $c$ let $\Phi(c)$ be the
product of the $n$ single-qubit phase gates $\operatorname{diag}(1, e^{2\pi i c / 2^{n - j}})$ on
the qubits $j = 0, \dots, n - 1$. Then:

1. for every natural number $c$ and every basis state $|b\rangle$,
   $\mathrm{QFT}^\dagger\, \Phi(c)\, \mathrm{QFT}\, |b\rangle = |(b + c) \bmod 2^n\rangle$;
2. for all natural numbers $c$ and $j$, with $n - j$ read as $0$ when $j > n$, the gate
   $\operatorname{diag}(1, e^{2\pi i c / 2^{n - j}})$, which $\Phi(c)$ applies to qubit $j$ when
   $j < n$, is the product of the gates $R_{n - j - l}$ over the bits $l < n - j$ of $c$ that are
   $1$, which are at most $n - j$ gates;
3. on $n + n$ qubits, again qubit $k$ being bit $k$ of the basis index, with a first register in
   the qubits $0, \dots, n - 1$ and a second register in the qubits $n, \dots, 2n - 1$, let $C$
   be the product of the controlled $R_{n - j - l}$ with control qubit $l$ of the first register
   and target qubit $j$ of the second register, over $j < n$ and $l < n - j$, and let
   $I \otimes \mathrm{QFT}$ apply the transform to the second register and the identity to the
   first; then for all basis states $|a\rangle$ and $|b\rangle$,
   $(I \otimes \mathrm{QFT})^\dagger\, C\, (I \otimes \mathrm{QFT})\, |a\rangle |b\rangle =
   |a\rangle |(a + b) \bmod 2^n\rangle$, and $C$ is a product of $n(n + 1)/2$ controlled gates;
4. the exact circuit for $\mathrm{QFT}$ on $n$ qubits, made of Hadamard gates and controlled gates
   $R_k$ followed by swaps that reverse the qubit order, multiplies to $\mathrm{QFT}$ and has at
   most $n^2$ gates;
5. for every natural number $k_{\max}$, let $\tilde U$ be the matrix of the circuit obtained from
   the circuit of item 4 by dropping its controlled gates $R_k$ with $k > k_{\max}$; then
   $\lVert \tilde U - \mathrm{QFT} \rVert \le 2\pi n / 2^{k_{\max}}$ in the operator norm for
   the Euclidean norm on $\mathbb C^{2^n}$, and the circuit has at most
   $n (k_{\max} + 1) + \lfloor n / 2 \rfloor$ gates;
6. for all natural numbers $k_{\max}$ and $c$, with $\tilde U$ as in item 5,
   $\lVert \tilde U^\dagger\, \Phi(c)\, \tilde U - \mathrm{QFT}^\dagger\, \Phi(c)\, \mathrm{QFT}
   \rVert \le 4\pi n / 2^{k_{\max}}$ in the same norm;
7. for every $\varepsilon > 0$, some $k_{\max}$ with
   $2^{k_{\max}} \le \max(1, 16 n / \varepsilon)$ makes the matrix $\tilde U$ of item 5 satisfy
   $\lVert \tilde U - \mathrm{QFT} \rVert \le \varepsilon$.

Source: derived here, for the adder of a classical constant in Section 2.1, the adder of two
registers in Fig. 2 and the exact and approximate transforms in Section 2.5 of S. Beauregard,
*Circuit for Shor's algorithm using $2n + 3$ qubits*, arXiv:quant-ph/0205095v3 (2003), which are
stated there for a register holding the Fourier transform of $b$, with $n + 1$ qubits in Section
2.1 to prevent overflow, for the exact transform with $O(n^2)$ operations, and for the approximate
transform with an error of order $n 2^{-k_{\max}}$, a cutoff $k_{\max}$ of order
$\lg(n / \varepsilon)$ and $O(n \lg n)$ gates; and for the approximate
transform of degree $m$ in Section 3 of A. Barenco, A. Ekert, K.-A. Suominen and P. Törmä,
*Approximate quantum Fourier transform and decoherence*, arXiv:quant-ph/9601018v1 (1996), which is
stated there with its count of gates and with entries differing from those of the exact transform
by phase factors $e^{i \epsilon}$, $|\epsilon| \le 2\pi L / 2^m$, on $L$ qubits. -/
theorem draper_qft_phase_adder (n : ℕ) :
    (∀ (c : ℕ) (b : Fin (2 ^ n)),
      ((qftMatrix (2 ^ n))ᴴ * draperPhaseLayer n c * qftMatrix (2 ^ n)) *ᵥ Pi.single b 1 =
        Pi.single ⟨(b.val + c) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩ 1) ∧
    (∀ c j : ℕ,
      Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I * c / 2 ^ (n - j))] =
        (((List.range (n - j)).filter fun l => decide (qBit l c = 1)).map fun l =>
          Matrix.diagonal ![1, Complex.exp (2 * Real.pi * Complex.I / 2 ^ (n - j - l))]).prod ∧
      ((List.range (n - j)).filter fun l => decide (qBit l c = 1)).length ≤ n - j) ∧
    ((∀ a b : Fin (2 ^ n),
      ((Matrix.reindex (qubitSplit n n) (qubitSplit n n) (1 ⊗ₖ qftMatrix (2 ^ n)))ᴴ *
          qftCircuitMatrix (n + n) (draperRegisterGates n) *
          Matrix.reindex (qubitSplit n n) (qubitSplit n n) (1 ⊗ₖ qftMatrix (2 ^ n))) *ᵥ
        Pi.single (qubitSplit n n (a, b)) 1 =
      Pi.single (qubitSplit n n
        (a, ⟨(a.val + b.val) % 2 ^ n, Nat.mod_lt _ (Nat.two_pow_pos n)⟩)) 1) ∧
      (draperRegisterGates n).length = n * (n + 1) / 2) ∧
    (qftCircuitMatrix n (qftGates n) = qftMatrix (2 ^ n) ∧ (qftGates n).length ≤ n ^ 2) ∧
    (∀ kmax : ℕ,
      ‖qftCircuitMatrix n (qftBandedGates n kmax) - qftMatrix (2 ^ n)‖ ≤
          2 * Real.pi * n / 2 ^ kmax ∧
        (qftBandedGates n kmax).length ≤ n * (kmax + 1) + n / 2) ∧
    (∀ kmax c : ℕ,
      ‖(qftCircuitMatrix n (qftBandedGates n kmax))ᴴ * draperPhaseLayer n c *
            qftCircuitMatrix n (qftBandedGates n kmax) -
          (qftMatrix (2 ^ n))ᴴ * draperPhaseLayer n c * qftMatrix (2 ^ n)‖ ≤
        4 * Real.pi * n / 2 ^ kmax) ∧
    (∀ ε : ℝ, 0 < ε → ∃ kmax : ℕ, (2 : ℝ) ^ kmax ≤ max 1 (16 * n / ε) ∧
      ‖qftCircuitMatrix n (qftBandedGates n kmax) - qftMatrix (2 ^ n)‖ ≤ ε) := by
  refine ⟨draper_add_const n, fun c j => ⟨diagonal_phase_eq_prod c (n - j), ?_⟩,
    ⟨draper_add_registers n, draperRegisterGates_length n⟩,
    ⟨qftCircuitMatrix_qftGates n, qftGates_length_le n⟩,
    fun kmax => ⟨norm_qftBanded_sub_le n kmax, qftBandedGates_length_le n kmax⟩,
    norm_draper_banded_sub_le n, fun ε hε => ?_⟩
  · exact (List.length_filter_le _ _).trans (List.length_range).le
  · obtain ⟨kmax, hk, herr⟩ := exists_kmax n hε
    exact ⟨kmax, hk, (norm_qftBanded_sub_le n kmax).trans herr⟩

end Cslib.Complexity.Classes.QuantumGates
