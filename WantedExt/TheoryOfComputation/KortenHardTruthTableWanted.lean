/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Computability.Complexity.Classes
public import WantedExt.TheoryOfComputation.CircuitComplexityWanted
public import WantedExt.TheoryOfComputation.RangeAvoidanceWanted

@[expose] public section

set_option autoImplicit false

namespace Cslib.KortenHardTruthTableWanted

open Cslib.Circuits Cslib.RangeAvoidanceWanted Cslib.SearchProblemsWanted
open Cslib.CircuitComplexityWanted Cslib.Complexity.Classes
open MetaMathlibExt MetaMathlibExt.BitstringEncoding MetaMathlibExt.ComplexityTheory

/-- The natural number with binary digits `bits`, least significant digit first. -/
def ofBinary (bits : List Bool) : ℕ :=
  bits.foldr (fun b k => 2 * k + b.toNat) 0

/-- The wire with index `k` of a program with `n` inputs and `g` gates: input `k` when
`k < n`, gate `k - n` when `n ≤ k < n + g`, and no wire otherwise. -/
def wireOf (n g k : ℕ) : Option (Wire n g) :=
  if hk : k < n then some (.input ⟨k, hk⟩)
  else if hg : k - n < g then some (.gate ⟨k - n, hg⟩)
  else none

/-- The De Morgan gate described by an operation code and two wire indices, in a program
with `n` inputs whose earlier gates number `g`. The codes `0` and `1` are the constants
`false` and `true`, `2` is negation of the first wire, and `3` and `4` are conjunction and
disjunction of the two wires; unused wire indices are ignored, and other codes or wire
indices out of range describe no gate. -/
def lineOf (n g : ℕ) (op a b : ℕ) : Option (Line Boolean.signature n g) :=
  match op with
  | 0 => some ⟨.const false, Fin.elim0⟩
  | 1 => some ⟨.const true, Fin.elim0⟩
  | 2 => (wireOf n g a).map fun w => ⟨.not, fun _ => w⟩
  | 3 => (wireOf n g a).bind fun wa => (wireOf n g b).map fun wb => ⟨.and, ![wa, wb]⟩
  | 4 => (wireOf n g a).bind fun wa => (wireOf n g b).map fun wb => ⟨.or, ![wa, wb]⟩
  | _ => none

/-- The program whose gates, listed from the last to the first, have the given operation
codes and wire indices, when every gate is well formed. -/
def programOfReversed (n : ℕ) :
    (gates : List (ℕ × ℕ × ℕ)) → Option (Program Boolean.signature n gates.length)
  | [] => some .empty
  | (op, a, b) :: rest =>
      (programOfReversed n rest).bind fun p =>
        (lineOf n rest.length op a b).map fun line => .gate p line

/-- **Gate-list descriptions of circuits.** A description lists, as binary numerals with the
least significant digit first, the number of inputs `n` and outputs `m`, then the gates in
order, each as an operation code and two wire indices (`lineOf`), then the output wires.
Wire `k` is input `k` when `k < n` and gate `k - n` otherwise. -/
abbrev CircuitDescription :=
  (List Bool × List Bool) × List (List Bool × List Bool × List Bool) × List (List Bool)

/-- The Avoid instance a gate-list description describes, if the description is well formed:
every gate reads only inputs and earlier gates, and there are exactly `m` output wires. -/
def ofDescription (d : CircuitDescription) : Option (AvoidInstance Boolean.signature) :=
  let n := ofBinary d.1.1
  let m := ofBinary d.1.2
  let gates := (d.2.1.map fun r => (ofBinary r.1, ofBinary r.2.1, ofBinary r.2.2)).reverse
  (programOfReversed n gates).bind fun p =>
    (d.2.2.mapM fun w => wireOf n gates.length (ofBinary w)).bind fun outs =>
      if h : outs.length = m then
        some ⟨n, m, ⟨p, fun j => outs[j.val]'(Nat.lt_of_lt_of_eq j.isLt h.symm)⟩⟩
      else none

/-- **Exponential time with an oracle.** For a Boolean oracle $O$ on bitstrings, the class
$\mathrm{E}^O$ consists of the decision problems $L$ for which there are a natural number $c$
and polynomial-time next-query and final-decision functions such that, for every bitstring $x$,
$L(x)$ is true exactly when the `evalOracle` computation with query-length cap $2^{c|x|}$ and
$2^{c|x|}$ adaptive queries to $O$ from the empty history returns true. This is the analogue
of `PWithOracle` with exponents linear in $|x|$, as `EXPWithOracle` of
`Cslib.ConstructiveSeparationWanted` is with polynomial exponents. -/
def EWithOracle (O : List Bool → Bool) : DecisionComplexityClass :=
  {L | ∃ c : ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    ∀ x : List Bool, L x ↔
      evalOracle (2 ^ (c * x.length)) nextQ final O x (2 ^ (c * x.length)) [] = true}

/-- **E with an NP oracle.** The class $\mathrm{E}^{\mathrm{NP}}$ consists of the decision
problems in $\mathrm{E}^O$ (`EWithOracle`) for some oracle $O$ in `NP`. -/
def EWithNP : DecisionComplexityClass :=
  {L | ∃ O ∈ NP, L ∈ EWithOracle O}

/-- **FP^NP algorithms for Avoid on infinitely many lengths.** Under a bitstring encoding of
Avoid instances, an oracle $O$ in `NP`, polynomials $p$ and $q$ and polynomial-time next-query
and output functions solve Avoid on infinitely many lengths when there are infinitely many
output lengths $N$ such that, on the encoding $s$ of every De Morgan circuit with $n$ inputs
and $N > n$ outputs, the `evalOracle` computation with query-length cap $q(|s|)$ and $p(|s|)$
queries to $O$ outputs an $N$-bit string outside the circuit's image. -/
def SolvesAvoidInfinitelyOften (e : BitstringEncoding (AvoidInstance Boolean.signature)) :
    Prop :=
  letI := e
  ∃ O ∈ NP, ∃ p q : Polynomial ℕ,
    ∃ nextQ : List Bool × List (List Bool × Bool) → List Bool,
    ∃ final : List Bool × List (List Bool × Bool) → List Bool,
    IsPolyTime nextQ ∧ IsPolyTime final ∧
    {N : ℕ | ∀ I : AvoidInstance Boolean.signature, I.m = N → I.n < I.m →
      avoid Boolean.interpretation (bitEncode I)
        (evalOracle (q.eval (bitEncode I).length) nextQ final O (bitEncode I)
          ((p.eval (bitEncode I).length)) []) = true}.Infinite

/-- **Korten: solving Avoid yields hard truth tables.** For De Morgan circuits
(`Boolean.signature`: binary AND and OR, NOT and the two constants; size counts gates):

1. *The truth-table circuit.* There are constants $c > 0$, $k$ and $m_0$ such that for every
   $m \ge m_0$, with $s = \lfloor 2^m / (c m) \rfloor$, there is a circuit
   $\mathrm{TT}_s : \{0,1\}^\ell \to \{0,1\}^{2^m}$ with
   $\ell < 2^m$ (stretch) and $\ell \le k \, s \, (\lfloor \log_2 s \rfloor + 1)$,
   with at most $(2^m)^k$ gates, whose every output is the truth table (`truthTable`, in
   lexicographic order) of an $m$-input circuit with at most $s$ gates, and whose every
   non-output is the truth table only of $m$-input circuits with more than $s$ gates.
2. *The consequence.* Let Avoid instances (`AvoidInstance`) be encoded so that gate-list
   descriptions (`CircuitDescription`) are converted into encodings in polynomial time. If
   Avoid has an $\mathrm{FP}^{\mathrm{NP}}$ algorithm on infinitely many lengths
   (`SolvesAvoidInfinitelyOften`, lengths counted by the output length of the instance),
   then there are a constant $c > 0$ and a language $L \in \mathrm{E}^{\mathrm{NP}}$ such that
   for infinitely many $n$, every $n$-input circuit computing $L$ on inputs of length $n$ has
   more than $\lfloor 2^n / (c n) \rfloor$ gates. Inputs $x : \{0,1\}^n$ are read as the
   bitstring `List.ofFn x`.

The hypothesis on the encoding ties it to gate-list descriptions: the algorithm's running time
is measured in the length of encodings that descriptions are converted into in polynomial time.

Source: [O. Korten, *The Hardest Explicit Construction*
(Definitions 4 and 5 and Theorem 1, pp. 9–10; Theorem 10 and Corollary 2,
pp. 19–20)][korten2021hardest]. Theorem 1
builds the circuit with $s = N / (2 \log N)$ for $N$-bit truth tables, encoding each gate in
$O(\log s)$ bits, and its proof gives the stretch for $N$ sufficiently large; the second
part of the proofs of Theorem 10 and Corollary 2 runs the $\mathrm{P}^{\mathrm{NP}}$
algorithm for Empty on that circuit to define an $\mathrm{E}^{\mathrm{NP}}$ language of
circuit complexity $2^n / (2n)$. The sources state the consequence for algorithms on all
lengths and lower bounds on all but finitely many lengths; the infinitely-often form is the
planned page's.

Source: [R. Kleinberg, O. Korten, D. Mitropolsky and C. Papadimitriou, *Total Functions in the
Polynomial Hierarchy* (§1 and §2, p. 44:5)][kleinberg2021total], which define Empty and give the
machine transforming concisely encoded circuits of size $N / (3 \log N)$ into truth tables. -/
public theorem_wanted korten_avoid_to_hard_truth_table :
    (∃ c k m₀ : ℕ, 0 < c ∧ ∀ m ≥ m₀,
      let s := 2 ^ m / (c * m)
      ∃ (ℓ : ℕ) (TT : Circuit Boolean.signature ℓ (2 ^ m)),
        ℓ < 2 ^ m ∧ ℓ ≤ k * s * (Nat.log 2 s + 1) ∧ TT.size ≤ (2 ^ m) ^ k ∧
        (∀ x : Fin ℓ → Bool, ∃ D : Circuit Boolean.signature m 1, D.size ≤ s ∧
          TT.eval Boolean.interpretation x =
            truthTable (fun z => D.eval Boolean.interpretation z 0)) ∧
        ∀ y : Fin (2 ^ m) → Bool, y ∉ Set.range (TT.eval Boolean.interpretation) →
          ∀ D : Circuit Boolean.signature m 1,
            truthTable (fun z => D.eval Boolean.interpretation z 0) = y → s < D.size) ∧
    ∀ e : BitstringEncoding (AvoidInstance Boolean.signature),
      (letI := e; IsPolyTime fun d : CircuitDescription => (ofDescription d).map bitEncode) →
      SolvesAvoidInfinitelyOften e →
      ∃ c : ℕ, 0 < c ∧ ∃ L ∈ EWithNP,
        {n : ℕ | ∀ D : Circuit Boolean.signature n 1,
          (∀ x : Fin n → Bool, D.eval Boolean.interpretation x 0 = L (List.ofFn x)) →
            2 ^ n / (c * n) < D.size}.Infinite

end Cslib.KortenHardTruthTableWanted
