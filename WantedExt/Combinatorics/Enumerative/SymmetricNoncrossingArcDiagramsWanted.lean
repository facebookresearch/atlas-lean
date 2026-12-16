/-
Copyright (c) Meta Platforms, Inc. and affiliates.
All rights reserved.

This source code is licensed under the license found in the
LICENSE file in the root directory of this source tree.
-/

module

public import Batteries.Util.ProofWanted
public import CSLibExt.Bioinformatics.RNA.PartitionFunction
public import MathlibExt.Combinatorics.Enumerative.MotzkinHumpPeakHeight
public import MathlibExt.Combinatorics.Enumerative.MotzkinNumber
public import MathlibExt.Combinatorics.Enumerative.SymmetricArcDiagrams
public import MathlibExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Enumeration of symmetric noncrossing arc diagrams

The enumeration of the symmetric simple RNA secondary structures and of the symmetric arc
diagrams of Motzkin type, from J. B. Gil and L. E. Lopez, *Enumeration of symmetric arc
diagrams*, Involve 16(1) (2023), 107–126, Sections 2 and 4, over the counts of
`MathlibExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagrams`: `S_n`
(`secondaryStructureCount`), `R_n` (`symmetricSecondaryStructureCount`), `M_n`
(`motzkinDiagramCount`) and `L_n` (`symmetricMotzkinDiagramCount`). The involutions with no
transposition `(i, i + 1)` are the arc diagrams with crossings
`MetaMathlibExt.ArcDiagram.crossingDiagrams`, and their symmetric elements are
`MetaMathlibExt.ArcDiagram.symmetricCrossingDiagrams`. Waterman's recursion is
`Cslib.Bioinformatics.RNA.PartitionFunction.watermanNumber` with minimum hairpin `1`, the
Motzkin numbers are `MetaMathlibExt.motzkinNumber`, and a Motzkin path with `n` steps is a word
`p : Fin n → Fin 3` with `MetaMathlibExt.IsMotzkinPrefix n 0 p` (steps `0 = D`, `1 = F`,
`2 = U`).
-/

@[expose] public section

namespace WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted

open NoncrossingPartition MetaMathlibExt Cslib.Bioinformatics.RNA.PartitionFunction

/-- **Enumeration of symmetric noncrossing arc diagrams** (Gil and Lopez, *Involve* 16(1) (2023)
107–126, Section 2: the remark after Figure 6, Theorem 2.1 quoted from Waterman (1978),
Theorem 2.2 and Proposition 2.4; Section 4: the Motzkin arc diagrams, the bijection `(4.1)` with
Motzkin paths, Theorems 4.2, 4.4 and 4.6). Write `S_n`, `R_n`, `M_n` and `L_n` for
`secondaryStructureCount n`, `symmetricSecondaryStructureCount n`, `motzkinDiagramCount n` and
`symmetricMotzkinDiagramCount n`.

1. For every `n`, the simple RNA secondary structures on `n` nodes correspond bijectively to the
involutions `σ` of `{0, …, n - 1}` with no transposition `(i, i + 1)`
(`ArcDiagram.crossingDiagrams n`) that avoid the pattern `3412` (there are no positions
`a < b < c < d` with `σ c < σ d < σ a < σ b`), the block of each node `i` being `{i, σ i}`; such
a structure is symmetric if and only if `σ` equals its reverse complement
`i ↦ n - 1 - σ (n - 1 - i)` (`ArcDiagram.symmetricCrossingDiagrams n`).
2. `S_1, …, S_7` are `1, 1, 2, 4, 8, 17, 37`; `S_0 = S_1 = S_2 = 1` and
`S_n = S_{n-1} + ∑_{j=3}^{n} S_{j-2} S_{n-j}` for every `n ≥ 3` (Waterman's recursion), so
`S_n = watermanNumber 1 n` for every `n`.
3. `R_1, …, R_10` are `1, 1, 2, 2, 4, 5, 9, 12, 21, 29`.
4. (Theorem 2.2.) `R_0 = R_1 = R_2 = 1`, `R_3 = R_4 = 2`, `R_5 = 4` and
`R_n = 2 R_{n-2} + ∑_{j=3}^{⌊n/2⌋} S_{j-2} R_{n-2j}` for every `n ≥ 6`.
5. (Proposition 2.4.) For every `n ≥ 1`, `R_{2n+1} = R_{2n} + R_{2n-1}` and
`R_{2n} = R_{2n-1} + R_{2n-2} - S_{n-1}` (in `ℤ`).
6. `M_1, …, M_6` are `1, 1, 2, 4, 9, 21`, and `M_{n+1}` is the Motzkin number `M(n)` for every
`n`; for every `n`, the arc diagrams of Motzkin type on `n + 1` nodes correspond bijectively to
the Motzkin paths with `n` steps, a diagram being symmetric if and only if its path equals its
mirror image (`p (n - 1 - i)` is the reverse of the step `p i` for every `i`).
7. (Theorem 4.2.) `L_0 = L_1 = L_2 = 1`, `L_3 = L_4 = 2` and
`L_n = 2 L_{n-2} + ∑_{j=3}^{⌊(n+1)/2⌋} M_{j-2} L_{n+2-2j}` for every `n > 4`.
8. (Theorem 4.4.) With `a_0 = 1` and `a_k = L_{2k-1}` for `k ≥ 1`, for every `n ≥ 1`,
`a_n = ∑_{j=0}^{n-1} M_{j+1} a_{n-1-j}` and `a_{n+1} = 3 a_n - M_n` (in `ℤ`).
9. (Theorem 4.6.) For every `n ≥ 1`, `L_{2n-1}` is the number of base-`3` numbers with `n`
digits whose digits sum to `n`: the numbers `k` with `3^{n-1} ≤ k < 3^n` whose base-`3`
digits sum to `n`. -/
public theorem_wanted symmetricArcDiagram_enumeration :
    (∀ n, ∃ e : {P : NoncrossingPartition n // P.IsMatching ∧ P.SeparatesAdjacent} ≃
        {σ : Fin n → Fin n // σ ∈ ArcDiagram.crossingDiagrams n ∧
          ¬ ∃ a b c d : Fin n, a < b ∧ b < c ∧ c < d ∧ σ c < σ d ∧ σ d < σ a ∧ σ a < σ b},
        ∀ P, (∀ i, P.1.block i = {i, (e P).1 i}) ∧
          (P.1.IsSymmetric ↔ (e P).1 ∈ ArcDiagram.symmetricCrossingDiagrams n)) ∧
    (List.range 7).map (fun n => secondaryStructureCount (n + 1)) = [1, 1, 2, 4, 8, 17, 37] ∧
    secondaryStructureCount 0 = 1 ∧ secondaryStructureCount 1 = 1 ∧
    secondaryStructureCount 2 = 1 ∧
    (∀ n, 3 ≤ n → secondaryStructureCount n = secondaryStructureCount (n - 1) +
      ∑ j ∈ Finset.Icc 3 n, secondaryStructureCount (j - 2) * secondaryStructureCount (n - j)) ∧
    (∀ n, secondaryStructureCount n = watermanNumber 1 n) ∧
    (List.range 10).map (fun n => symmetricSecondaryStructureCount (n + 1)) =
      [1, 1, 2, 2, 4, 5, 9, 12, 21, 29] ∧
    symmetricSecondaryStructureCount 0 = 1 ∧ symmetricSecondaryStructureCount 1 = 1 ∧
    symmetricSecondaryStructureCount 2 = 1 ∧ symmetricSecondaryStructureCount 3 = 2 ∧
    symmetricSecondaryStructureCount 4 = 2 ∧ symmetricSecondaryStructureCount 5 = 4 ∧
    (∀ n, 6 ≤ n → symmetricSecondaryStructureCount n =
      2 * symmetricSecondaryStructureCount (n - 2) + ∑ j ∈ Finset.Icc 3 (n / 2),
        secondaryStructureCount (j - 2) * symmetricSecondaryStructureCount (n - 2 * j)) ∧
    (∀ n, 1 ≤ n →
      symmetricSecondaryStructureCount (2 * n + 1) =
          symmetricSecondaryStructureCount (2 * n) +
            symmetricSecondaryStructureCount (2 * n - 1) ∧
        (symmetricSecondaryStructureCount (2 * n) : ℤ) =
          symmetricSecondaryStructureCount (2 * n - 1) +
            symmetricSecondaryStructureCount (2 * n - 2) - secondaryStructureCount (n - 1)) ∧
    motzkinDiagramCount 1 = 1 ∧ motzkinDiagramCount 2 = 1 ∧ motzkinDiagramCount 3 = 2 ∧
    motzkinDiagramCount 4 = 4 ∧ motzkinDiagramCount 5 = 9 ∧ motzkinDiagramCount 6 = 21 ∧
    (∀ n, motzkinDiagramCount (n + 1) = motzkinNumber n) ∧
    (∀ n, ∃ e : {P : NoncrossingPartition (n + 1) // P.SeparatesAdjacent} ≃
        {p : Fin n → Fin 3 // IsMotzkinPrefix n 0 p},
        ∀ P, P.1.IsSymmetric ↔ ∀ i, (e P).1 i.rev = ((e P).1 i).rev) ∧
    symmetricMotzkinDiagramCount 0 = 1 ∧ symmetricMotzkinDiagramCount 1 = 1 ∧
    symmetricMotzkinDiagramCount 2 = 1 ∧ symmetricMotzkinDiagramCount 3 = 2 ∧
    symmetricMotzkinDiagramCount 4 = 2 ∧
    (∀ n, 4 < n → symmetricMotzkinDiagramCount n =
      2 * symmetricMotzkinDiagramCount (n - 2) + ∑ j ∈ Finset.Icc 3 ((n + 1) / 2),
        motzkinDiagramCount (j - 2) * symmetricMotzkinDiagramCount (n + 2 - 2 * j)) ∧
    (let a : ℕ → ℕ := fun k => if k = 0 then 1 else symmetricMotzkinDiagramCount (2 * k - 1)
      ∀ n, 1 ≤ n → a n = ∑ j ∈ Finset.range n, motzkinDiagramCount (j + 1) * a (n - 1 - j) ∧
        (a (n + 1) : ℤ) = 3 * a n - motzkinDiagramCount n) ∧
    (∀ n, 1 ≤ n → symmetricMotzkinDiagramCount (2 * n - 1) =
      ((Finset.Ico (3 ^ (n - 1)) (3 ^ n)).filter fun k => (Nat.digits 3 k).sum = n).card)

end WantedExt.Combinatorics.Enumerative.SymmetricNoncrossingArcDiagramsWanted
