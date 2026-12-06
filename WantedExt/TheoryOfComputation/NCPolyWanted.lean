/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Computability.Complexity.Classes

@[expose] public section

namespace Cslib.NCPolyWanted

open Cslib.Complexity.Classes
open MetaMathlibExt.BitstringEncoding

/-!
# The class NC(poly)

`NC(poly)` is the class of promise problems decided by families of bounded fan-in Boolean
circuits of polynomial depth (and hence size at most `2 ^ poly(n)`) that are polynomial-space
uniform: a description of any gate of `C n` and of its inputs is computable in space
polynomial in `n`. It is the polynomial-depth analogue of `NC = ⋃ k, NCK k`
(`Cslib.Complexity.Classes.NC`), whose circuits have depth `O(log^k n)` and polynomial size.

The circuits are the flat gate lists (`ACGate`) used by `NCK`, with the same conventions: every
gate references only earlier gates, there are no `mod` gates, every and gate and every or gate
has at most two inputs, and the circuit accepts when its last gate evaluates to true. The size
bound `2 ^ p(n)` is stated explicitly, as the page's parenthetical notes. Uniformity asks for two
polynomial-space computations: one gives the number of gates of `C n` from `1^n`, so the extent
of `C n` and its output gate (the last gate) are uniformly determined, and one gives the
description of a given gate. A promise problem is a pair `(Yes, No)` of sets of bitstrings, as
for `QMAPromise`; no condition is imposed on bitstrings outside `Yes ∪ No`.

Sources: A. Borodin, "On relating time and space to size and depth", SIAM Journal on Computing
6(4) (1977); R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM
58(6) (2011), arXiv:0907.4737.
-/

/-- **Polynomial-space computable functions.** A function $f$ from bitstrings to bitstrings is
polynomial-space computable when there are a natural number $d$ and a time bound
$t : \mathbb{N} \to \mathbb{N}$ such that some multi-tape Turing machine with binary alphabet and
finitely many states, on every bitstring input $x$, halts with output $f(x)$ within $t(|x|)$
steps and visits at most $|x|^d + d$ work-tape cells in total. This is the polynomial-space
counterpart of `LogSpaceComputable`. -/
def PolySpaceComputable (f : List Bool → List Bool) : Prop :=
  ∃ d, ∃ t : ℕ → ℕ,
    _root_.Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength f
      ⟨id, Function.injective_id⟩ ⟨id, Function.injective_id⟩ t (fun m => m ^ d + d)

/-- **Polynomial-space uniform circuit families.** A family $(C_n)_{n \in \mathbb{N}}$ of flat
Boolean circuits, $C_n$ having $n$ inputs, is polynomial-space uniform when there are two
polynomial-space computable functions $S$ and $D$ on bitstrings such that, for every $n$:

* decoding $S(1^n)$ as a natural number (in binary) succeeds and returns the number of gates of
  $C_n$, where $1^n$ is the string of $n$ ones; so the extent of $C_n$, and hence its output
  gate (the last gate), is computed in space polynomial in $n$;
* for every gate index $j$ of $C_n$, decoding $D$ applied to the encoding of the pair $(1^n, j)$
  (the string of $n$ ones, followed by $j$ in binary) as a (gate kind, references) pair succeeds
  and returns the serial encoding of gate $j$ of $C_n$: its kind and the indices of the gates or
  inputs it reads.

When $C_n$ has at most $2^{p(n)}$ gates for a polynomial $p$, the gate count has $O(p(n))$ bits
and the input $(1^n, j)$ has length $O(n + p(n))$, so all of these are computed in space
polynomial in $n$. -/
def PolySpaceUniformCircuitFamily (C : (n : ℕ) → List (ACGate n)) : Prop :=
  (∃ size : List Bool → List Bool, PolySpaceComputable size ∧
    ∀ n, bitDecode (size (List.replicate n true)) = some (C n).length) ∧
  ∃ desc : List Bool → List Bool, PolySpaceComputable desc ∧
    ∀ n j (hj : j < (C n).length),
      bitDecode (desc (bitEncode ((List.replicate n true, j) : List Bool × ℕ))) =
        some (acGateToPair ((C n)[j]'hj))

/-- **The class NC(poly).** $\mathsf{NC}(\mathrm{poly})$ is a set of promise problems
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$, pairs of sets of bitstrings, characterized as
follows: for all sets of bitstrings $\Pi_{\mathrm{yes}}$ and $\Pi_{\mathrm{no}}$, the pair
$(\Pi_{\mathrm{yes}}, \Pi_{\mathrm{no}})$ is in $\mathsf{NC}(\mathrm{poly})$ if and only if there
are polynomials $p$ and $q$ with natural number coefficients and a polynomial-space uniform
family of flat Boolean circuits $(C_n)_{n \in \mathbb{N}}$, where $C_n$ has $n$ inputs, such that
for every $n$ the circuit $C_n$ is well formed, has no $\mathrm{mod}$ gates, has at most two
inputs at every and gate and every or gate, has at most $2^{p(n)}$ gates, has depth at most
$q(n)$, and, for every bitstring $x$ of length $n$: if $x \in \Pi_{\mathrm{yes}}$ then $C_n$ has
a last gate and that gate evaluates to true on input $x$; if $x \in \Pi_{\mathrm{no}}$ then it is
not the case that $C_n$ has a last gate evaluating to true on input $x$.

So $\mathsf{NC}(\mathrm{poly})$ consists of the promise problems decided by bounded fan-in
circuit families of depth $\mathrm{poly}(n)$ and size $2^{\mathrm{poly}(n)}$ in which the number
of gates, and a description of any gate and its inputs, are computable in space
$\mathrm{poly}(n)$. It is the polynomial-depth analogue of
$\mathsf{NC} = \bigcup_k \mathsf{NC}^k$ (`NC`), whose log-space uniform circuits have
polynomial size and depth $O(\log^k n)$.

The gate basis (inputs, constants, negation, and fan-in-two conjunction and disjunction), the
explicit size bound $2^{p(n)}$, and the polynomial-space computable gate count, which fixes the
output gate uniformly, are the standard conventions behind the sources' uniformity condition.

Sources: A. Borodin, "On relating time and space to size and depth", SIAM Journal on Computing
6(4) (1977); R. Jain, Z. Ji, S. Upadhyay and J. Watrous, "QIP = PSPACE", Journal of the ACM
58(6) (2011), arXiv:0907.4737. -/
public def_wanted NCPoly :
    {S : Set (Set (List Bool) × Set (List Bool)) //
      ∀ Yes No : Set (List Bool), (Yes, No) ∈ S ↔
        ∃ p q : Polynomial ℕ, ∃ C : (n : ℕ) → List (ACGate n),
          PolySpaceUniformCircuitFamily C ∧
          ∀ n, WellFormedCircuit (C n) ∧ IsModFree (C n) ∧ IsFanInLeTwo (C n) ∧
            (C n).length ≤ 2 ^ p.eval n ∧
            circuitDepth (C n) ≤ q.eval n ∧
            ∀ x : List Bool, x.length = n →
              (x ∈ Yes →
                (circuitEval (C n) (fun i => x.getD (i : ℕ) false)).getLast? = some true) ∧
              (x ∈ No →
                (circuitEval (C n) (fun i => x.getD (i : ℕ) false)).getLast? ≠ some true)}

end Cslib.NCPolyWanted
