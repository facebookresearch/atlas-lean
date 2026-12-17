/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import MathlibExt.Computability.Complexity
public import MathlibExt.Computability.BinaryNatEncoding
public import CSLibExt.Logics.Propositional.CNF.Semantics
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.Pi

/-!
# The MAX-3SAT objective of Håstad's theorem

The objective of `hastad_max3sat_inapproximability`. A MAX-3SAT instance is a bitstring that
decodes to a pair `(u, φ)` of a bitstring `u`, giving the number of variables `|u|` in unary, and a
CNF formula `φ`. The value `hastadVal x a` of an assignment `a` is the number of clauses of `φ` it
satisfies, counted with multiplicity, when every variable of `φ` is below `|u|` and every clause
is nondegenerate (`hastadNondegenerate`: exactly three literals on pairwise distinct variables, no
complementary pair); it is `0` on every other bitstring. The optimum `hastadOpt x` is the largest
value of an assignment of length `|x|`, which has at least `|u|` bits.

Nondegeneracy is what makes `7/8` the random-assignment threshold: a uniformly random assignment
satisfies a nondegenerate clause with probability exactly `7/8`, while `(x ∨ x ∨ y)` is satisfied
with probability `3/4`, `(x ∨ x ∨ x)` with probability `1/2` and a clause with a complementary pair
always.

Source: J. Håstad, "Some optimal inapproximability results", Journal of the ACM 48 (2001),
798-859, §2.2 (the problem Max-E3-Sat) and Theorem 6.1.
-/

@[expose] public section

namespace MetaMathlibExt.Complexity.KeyTheorems.Hastad

/-- **Nondegenerate 3-clauses.** A clause, given as a list of literals $(v, s)$ with variable
index $v \in \mathbb{N}$ and polarity $s$, is nondegenerate if it has exactly three literals,
its variable indices are pairwise distinct, and it contains no complementary pair, that is, no
two literals $(v, s)$ and $(v, \lnot s)$. -/
def hastadNondegenerate (clause : List (ℕ × Bool)) : Bool :=
  decide (clause.length = 3 ∧ (clause.map Prod.fst).Nodup) &&
    !clause.any (fun l => (l.1, !l.2) ∈ clause)

/-- **Value of a MAX-3SAT assignment.** For bitstrings $x$ and $a$, read $a$ as the assignment
giving variable $v$ the value $a_v$ if $v < |a|$ and false otherwise. If $x$ decodes, under the
canonical bitstring decoding, to a pair $(u, \varphi)$ of a bitstring $u$ and a CNF formula
$\varphi$ in which every variable index is less than $|u|$ and every clause is nondegenerate,
then the MAX-3SAT value of $a$ on $x$ is the number of clauses of $\varphi$, counted with
multiplicity, that contain a literal $(v, s)$ whose variable gets the value $s$. Otherwise the
value is $0$.

The bitstring $u$ gives the number of variables in unary. Since degenerate and malformed
instances get value $0$, the $7/8$ random-assignment bound holds on every instance with nonzero
value. -/
def hastadVal (x : List Bool) (a : List Bool) : ℚ :=
  match MetaMathlibExt.BitstringEncoding.bitDecode
      (α := List Bool × Cslib.Logic.LegacyPL.CNF) x with
  | some (u, φ) =>
    if (∀ clause ∈ φ, ∀ l ∈ clause, l.1 < u.length) ∧
        ∀ clause ∈ φ, hastadNondegenerate clause then
      (φ.filter (fun clause =>
        clause.any (fun l => (fun v => a.getD v false) l.1 = l.2))).length
    else 0
  | none => 0

/-- **Optimum of a MAX-3SAT instance.** The MAX-3SAT optimum of a bitstring $x$ is the maximum,
over all bitstrings $a$ of length $|x|$, of the MAX-3SAT value of $a$ on $x$. -/
noncomputable def hastadOpt (x : List Bool) : ℚ :=
  Finset.max' (Finset.univ.image (fun a : Fin x.length → Bool => hastadVal x (List.ofFn a)))
    (Finset.image_nonempty.mpr Finset.univ_nonempty)

end MetaMathlibExt.Complexity.KeyTheorems.Hastad
