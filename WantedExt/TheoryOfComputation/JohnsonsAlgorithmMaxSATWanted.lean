/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Algorithms.SAT.MaxSAT.Johnson
public import CSLibExt.Computability.Machines.Turing.MultiTape.TimeSpace
public import WantedExt.Complexity.KeyTheorems.MaxThreeSATMAXSNPCompleteWanted

@[expose] public section

set_option autoImplicit false

namespace MetaMathlibExt.TheoryOfComputation.JohnsonsAlgorithmMaxSAT

open MetaMathlibExt.BitstringEncoding
open Cslib.Logic.LegacyPL

open Cslib.Algorithms.SAT.MaxSAT

/-- For $n \in \mathbb{N}$ and a CNF $\varphi$, a list of clauses of signed literals over variables
indexed by natural numbers, the formula over the variables $0, \dots, n - 1$ obtained by keeping
every clause of $\varphi$ in order, removing from each clause the literals whose variable index is
at least $n$, and replacing each clause by the set of its remaining literals. -/
def toFormula (n : ℕ) (φ : CNF) : Johnson.Formula n :=
  φ.map fun C => (C.filterMap fun l =>
    if h : l.1 < n then some ((⟨l.1, h⟩ : Fin n), l.2) else none).toFinset

/-- For a bitstring $w$: if $w$ decodes as a pair of a bitstring $u$ and a CNF $\varphi$, a list of
clauses of signed literals over variables indexed by natural numbers, the output is the list, in
variable order, of the $|u|$ bits of Johnson's assignment for the formula obtained from $\varphi$ by
the conversion to $|u|$ variables; otherwise the output is the empty list. -/
def algorithm (w : List Bool) : List Bool :=
  match bitDecode (α := List Bool × CNF) w with
  | some (u, φ) => List.ofFn (Johnson.assign (toFormula u.length φ))
  | none => []

/-- **Johnson's MAX-SAT approximation algorithm.** The existing Johnson sweep,
which fixes variables in increasing order by comparing exact conditional
expectations and chooses true on ties, has one binary finite-state multi-tape
implementation running in polynomial time in the encoded input length. Its
encoded input-output graph belongs to the same model's class `P`.

For every finite CNF whose variable indices lie below its declared unary
variable count, the output is the Johnson assignment and is a feasible
bitstring. If every clause contains at least `k` distinct signed literals, it
satisfies at least `1 - (1/2)^k` times the number of clause occurrences and at
least that factor times the count for every assignment.
Duplicate literals do not increase the width, duplicate clauses count
separately, and complementary literals are allowed. Count inequalities also
cover the empty formula.

On valid encoded clauses of at most three literals, `max3SATVal` agrees with
Johnson's satisfied-clause count for every feasible assignment. In particular,
clauses with exactly three distinct signed literals give a `7/8` approximation
for MAX-E3SAT, both against the number of clauses and against every feasible
assignment. The unary count and assignment-length condition are the existing
MAX-3SAT encoding conventions, not restrictions on the mathematical CNF.

Sources: D. S. Johnson, "Approximation Algorithms for Combinatorial Problems",
Journal of Computer and System Sciences 9(3), 1974; D. P. Williamson and
D. B. Shmoys, *The Design of Approximation Algorithms*, Cambridge University
Press, 2011, §5.2, <https://www.designofapproxalgs.com/book.pdf>. -/
public theorem_wanted johnsons_algorithm_max_sat_approximation :
    (∃ (c d : ℕ) (s : ℕ → ℕ),
      Turing.MultiTapeTM.ComputableInTimeAndSpaceOfLength algorithm
        (Function.Embedding.refl _) (Function.Embedding.refl _)
        (fun n => c * (n + 1) ^ d) s) ∧
    {z | ∃ w a : List Bool,
      bitDecode (α := List Bool × List Bool) z = some (w, a) ∧
        algorithm w = a} ∈ Cslib.Turing.MultiTapeTM.Classes.P ∧
    ∀ (w u : List Bool) (φ : CNF),
      bitDecode (α := List Bool × CNF) w = some (u, φ) →
      (∀ C ∈ φ, ∀ l ∈ C, l.1 < u.length) →
      let F := toFormula u.length φ
      algorithm w = List.ofFn (Johnson.assign F) ∧
      (algorithm w).length = u.length ∧ (algorithm w).length ≤ w.length ∧
      (∀ k : ℕ, (∀ C ∈ φ, k ≤ C.toFinset.card) →
        (1 - (1 / 2 : ℚ) ^ k) * φ.length ≤ Johnson.satCount F (Johnson.assign F) ∧
        ∀ x : Fin u.length → Bool,
          (1 - (1 / 2 : ℚ) ^ k) * Johnson.satCount F x ≤
            Johnson.satCount F (Johnson.assign F)) ∧
      ((∀ C ∈ φ, C.length ≤ 3) →
        ∀ a : List Bool, a.length ≤ w.length →
          Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal w a =
            (Johnson.satCount F (fun i => a.getD i.val false) : ℚ)) ∧
      ((∀ C ∈ φ, C.length = 3 ∧ C.Nodup) →
        (7 / 8 : ℚ) * φ.length ≤
          Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal w (algorithm w) ∧
        ∀ a : List Bool, a.length ≤ w.length →
          (7 / 8 : ℚ) * Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal w a ≤
            Complexity.KeyTheorems.MaxThreeSATMAXSNPComplete.max3SATVal w (algorithm w))

end MetaMathlibExt.TheoryOfComputation.JohnsonsAlgorithmMaxSAT
