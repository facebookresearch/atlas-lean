/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.BinaryNatEncoding
public import MathlibExt.Computability.Complexity

/-!
# Range avoidance for explicit `NC⁰₂` circuits in polynomial time

An `NC⁰₂` circuit is given explicitly, as in the source: a number `n` of input bits and, for each
output bit in order, the two input positions it reads and the truth table of a two-input Boolean
function. Natural numbers use their binary bitstring encoding, and pairs and lists use the
self-delimiting encodings of `MetaMathlibExt.BitstringEncoding`. Polynomial time is
`MetaMathlibExt.ComplexityTheory.IsPolyTime`, a deterministic multi-stack Turing machine bound in
the encoded input length. The algorithm is total; its specification constrains only well-formed
instances with more outputs than inputs.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2 and
Theorem 3, p. 20:5. The explicit input format is chosen here.
-/

@[expose] public section

set_option autoImplicit false

namespace Cslib.NC0TwoAvoidWanted

open MetaMathlibExt.ComplexityTheory (IsPolyTime)

/-- An output gate of an explicit `NC⁰₂` circuit: a pair `(i, j)` of input positions and a
truth table `((t₀₀, t₀₁), (t₁₀, t₁₁))`, where `t_ab` is the gate's value when input `i` has value
`a` and input `j` has value `b`, writing `0` for `false` and `1` for `true`. The two positions may
coincide.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2, p. 20:5
(an `NC⁰₂` circuit is one in which each output bit depends on only two input bits). The truth-table
format is chosen here. -/
abbrev NC0TwoGate := (ℕ × ℕ) × ((Bool × Bool) × (Bool × Bool))

/-- The value of a gate when its first input position has value `a` and its second has value
`b`: the entry `t_ab` of its truth table.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2, p. 20:5.
The truth-table format is chosen here. -/
def NC0TwoGate.value (g : NC0TwoGate) (a b : Bool) : Bool :=
  match a, b with
  | false, false => g.2.1.1
  | false, true => g.2.1.2
  | true, false => g.2.2.1
  | true, true => g.2.2.2

/-- An explicit `NC⁰₂` circuit `C : {0,1}ⁿ → {0,1}ᵐ`: the number `n` of input bits together with
the list of its `m` output gates, one for each output bit, in order.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2, p. 20:5.
The list format is chosen here. -/
abbrev NC0TwoCircuit := ℕ × List NC0TwoGate

/-- A circuit is well formed when every gate reads two input positions below its number `n` of
input bits. A circuit with at least one gate is therefore well formed only when `n ≥ 1`; the format
cannot express a circuit with no inputs and some outputs.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2, p. 20:5.
The list format is chosen here. -/
def NC0TwoCircuit.WellFormed (C : NC0TwoCircuit) : Prop :=
  ∀ g ∈ C.2, g.1.1 < C.1 ∧ g.1.2 < C.1

/-- The output of a circuit on an input `x`, a list of input bits: the list of the values of its
gates, in order, each read at the bits of `x` in its two input positions. A position beyond the
end of `x` reads `false`.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, §1.1.2, p. 20:5.
The list format is chosen here. -/
def NC0TwoCircuit.eval (C : NC0TwoCircuit) (x : List Bool) : List Bool :=
  C.2.map fun g => NC0TwoGate.value g (x.getD g.1.1 false) (x.getD g.1.2 false)

/-- **Guruswami–Lyu–Wang: `NC⁰₂`-Avoid is solvable in polynomial time.** There is a deterministic
polynomial-time algorithm `A` that, given a well-formed explicit `NC⁰₂` circuit
`C : {0,1}ⁿ → {0,1}ᵐ` with `m > n`, outputs a string `A C` of `m` bits that is not in the range
of `C`: no input of `n` bits is mapped to it. Polynomial time is `IsPolyTime` for the canonical
bitstring encodings of circuits and of lists of bits. Nothing is required of the output on other
inputs. A well-formed circuit with `m > n` has a gate, so `n ≥ 1`: the statement covers circuits
with at least one input.

Source: V. Guruswami, X. Lyu and X. Wang, "Range Avoidance for Low-Depth Circuits and
Connections to Pseudorandomness", APPROX/RANDOM 2022, LIPIcs 245, Article 20, Theorem 3, p. 20:5;
the algorithm is deterministic, per the paragraph before Theorem 3. The explicit input format is
chosen here. -/
public theorem_wanted nc0_two_avoid_in_poly_time :
    ∃ A : NC0TwoCircuit → List Bool, IsPolyTime A ∧
      ∀ C : NC0TwoCircuit, NC0TwoCircuit.WellFormed C → C.1 < C.2.length →
        (A C).length = C.2.length ∧
          ∀ x : List Bool, x.length = C.1 → NC0TwoCircuit.eval C x ≠ A C

end Cslib.NC0TwoAvoidWanted
