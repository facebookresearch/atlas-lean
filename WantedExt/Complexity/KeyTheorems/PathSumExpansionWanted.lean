/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Path-sum expansion of quantum circuit amplitudes

Source:
S. Aaronson, MIT 6.845 Quantum Complexity Theory, Lecture 4 (scribe notes),
Fall 2010, §2.4. `https://old.ocw.mit.edu/courses/electrical-engineering-and-computer-science/6-845-quantum-complexity-theory-fall-2010/lecture-notes/MIT6_845F10_lec04.pdf`
-/
module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Defs
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.PathSumExpansion

open Cslib.Complexity.Classes

/-!
# Path-sum expansion of quantum circuit amplitudes

For a circuit `U = U_T ⋯ U_1` of `T ≥ 1` gate operators on a finite-dimensional
space of computational basis states and basis states `x, y`, the amplitude
`⟨y|U|x⟩` is the sum, over all sequences `z_1, …, z_{T-1}` of intermediate
computational basis states, of the product of the single-gate amplitudes
`⟨y|U_T|z_{T-1}⟩ ⋯ ⟨z_1|U_1|x⟩`. Each factor is an entry of a single gate.
This is the Feynman path-integral form of matrix multiplication. It holds for
arbitrary complex gate operators: unitarity is the source's setting, not a
need of the identity. The fixed finite efficiently computable gate set and
the encoding and precision accounting used to turn term-by-term evaluation of
this sum into a `PSPACE` simulation belong to the `BQP ⊆ PSPACE` page, not to
this statement.
-/

/-- **Single-gate amplitude between computational basis states.** For a 2-local
gate on `N` qubits and computational basis states `a` (input) and `b`
(output), labelling `Fin (2 ^ N)`, this is the amplitude of going from `a` to
`b` through the gate: the gate applied to the basis vector concentrated at
`a`, evaluated at `b`. It is the `(b, a)` entry of the gate viewed as a
`2 ^ N × 2 ^ N` matrix. -/
def gateAmp (N : ℕ) (gate : QGate) (a b : Fin (2 ^ N)) : ℂ :=
  applyGate N gate (fun s => if s = a then 1 else 0) b

/-- **Full-dimensional matrix of a repository 2-local gate.** The `(b, a)`
entry is the single-gate amplitude `gateAmp` from `a` to `b`, reusing
`Cslib.Complexity.Classes.applyGate`. This exhibits the repository's
rationally encoded 2-local gates as an instance of the general gate operators
in `path_sum_expansion` below. -/
def gateOpMatrix (N : ℕ) (gate : QGate) : Matrix (Fin (2 ^ N)) (Fin (2 ^ N)) ℂ :=
  fun b a => gateAmp N gate a b

/-- **Sequential application of square matrices to a state vector.** The
matrices of the list are applied in order: the head first, the last next.
For `List.ofFn M` this applies `M 0`, then `M 1`, and so on, matching the
order in which `Cslib.Complexity.Classes.applyCircuit` applies circuit gates. -/
def applyMatrices {d : ℕ} (Ms : List (Matrix (Fin d) (Fin d) ℂ))
    (ψ : Fin d → ℂ) : Fin d → ℂ :=
  Ms.foldl (fun ψ M => M.mulVec ψ) ψ

/-- **Earlier endpoint of the `k`-th factor along a path.** For a path `z`
through the intermediate basis states, the `k`-th factor (counting from `0`)
starts at the initial state `x` when `k = 0` and at the intermediate state
`z_{k-1}` otherwise. -/
def pathPrev {d T : ℕ} (x : Fin d) (z : Fin (T - 1) → Fin d)
    (k : Fin T) : Fin d :=
  if h : k.val = 0 then x else z ⟨k.val - 1, by have hk := k.isLt; omega⟩

/-- **Later endpoint of the `k`-th factor along a path.** For a path `z`
through the intermediate basis states, the `k`-th factor (counting from `0`)
ends at the final state `y` when `k + 1 = T` and at the intermediate state
`z_{k+1}` otherwise. -/
def pathNext {d T : ℕ} (y : Fin d) (z : Fin (T - 1) → Fin d)
    (k : Fin T) : Fin d :=
  if h : k.val + 1 = T then y else z ⟨k.val, by have hk := k.isLt; omega⟩

/-- **Path-sum expansion of a quantum circuit amplitude.** Let `U = U_T ⋯ U_1`
be a product of `T ≥ 1` arbitrary square gate operators on a `d`-dimensional
space of computational basis states, applied in order (`U_1` first) to the
basis state `x`. The amplitude of the basis state `y` in the resulting state
is the sum, over all sequences of intermediate basis states
`z_1, …, z_{T-1}`, of the product of the single-gate amplitudes
`⟨y|U_T|z_{T-1}⟩ ⋯ ⟨z_2|U_2|z_1⟩ ⟨z_1|U_1|x⟩`.

This is the Feynman path-integral form of matrix multiplication. It holds for
arbitrary complex matrices: unitarity is the source's setting, not a need of
the identity, so no unitarity is hypothesized. The source's gates each act on
at most two of `N` qubits (`d = 2 ^ N`): a two-local gate is the instance
`M k = gateOpMatrix N g_k`, and a one-local gate is the instance obtained by
embedding it as a full-dimensional operator (for example by tensoring with
the identity on the remaining qubits); no two-address well-formedness
(`QGateWellFormed`) is required, so one-qubit circuits (`N = 1`, for example
a single Pauli `X` gate) and gates with arbitrary complex entries (for
example Hadamard entries `±1/√2`, which the rational gate encoding cannot
express) are covered. The fixed finite efficiently computable gate set, and
the encoding and precision accounting used to turn term-by-term evaluation of
this sum into a `PSPACE` simulation, belong to the `BQP ⊆ PSPACE` page, not
to this statement.

Source: S. Aaronson, MIT 6.845 Quantum Complexity Theory, Lecture 4 (scribe
notes), Fall 2010, §2.4. `https://old.ocw.mit.edu/courses/electrical-engineering-and-computer-science/6-845-quantum-complexity-theory-fall-2010/lecture-notes/MIT6_845F10_lec04.pdf` -/
public theorem_wanted path_sum_expansion :
    ∀ (d T : ℕ) (M : Fin T → Matrix (Fin d) (Fin d) ℂ) (x y : Fin d),
      0 < T →
      applyMatrices (List.ofFn M) (fun s => if s = x then 1 else 0) y =
        ∑ z : Fin (T - 1) → Fin d,
          ∏ k : Fin T, M k (pathNext y z k) (pathPrev x z k)

end MetaMathlibExt.Complexity.KeyTheorems.PathSumExpansion
