/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

/-
# Cayley's formula for transposition word length in the symmetric group

The Cayley distance from the identity in the generating set of all transpositions
equals `n - c(π)`, where `c(π)` counts the disjoint cycles of `π` including fixed points.
-/

module

public import Batteries.Util.ProofWanted
public import Mathlib.Basic.Real.Basic
public import Mathlib.GroupTheory.Perm.Cycle.Type
public import WantedExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

@[expose] public section

namespace MathlibExt.GroupTheory.CayleyTranspositionWordLengthWanted

open MathlibExt.GroupTheory.AmenableHilbertCompressionOWR3477Problem016Wanted

def allTranspositions (n : ℕ) : Finset (Equiv.Perm (Fin n)) :=
  (Finset.univ.filter (fun p : Fin n × Fin n => p.1 < p.2)).image
    (fun p => Equiv.swap p.1 p.2)

/-- **Cayley's formula for transposition word length.** For every `n ≥ 1` and every
permutation `π` of `Fin n` (the Lean rendering of `Sₙ`), the Cayley distance from the
identity to `π` in the generating set of all transpositions equals `n - c(π)`, where
`c(π)` is the total number of disjoint cycles of `π` including fixed points, read off as
`(Equiv.Perm.partition π).parts.card`:
`wordDist (allTranspositions n) 1 π = n - c(π)`.

Sources: A. Cayley, *Note on the theory of permutations*, Philos. Mag. (3) 34(232) (1849),
527–529, DOI 10.1080/14786444908646287; P. Diaconis, *Group Representations in Probability
and Statistics*, IMS Lecture Notes–Monograph Series 11 (1988), Chapter 6, Section B, DOI
10.1214/lnms/1215467407; R. P. Stanley, *Enumerative Combinatorics*, Vol. 1, 2nd ed.,
Cambridge University Press (2012), Section 1.3, DOI 10.1017/cbo9781139058520. -/
public theorem_wanted cayleyTranspositionWordLength_eq (n : ℕ) (hn : 1 ≤ n)
    (π : Equiv.Perm (Fin n)) :
    wordDist (allTranspositions n) 1 π =
      ((n - (Equiv.Perm.partition π).parts.card : ℕ) : ℝ)

end MathlibExt.GroupTheory.CayleyTranspositionWordLengthWanted
