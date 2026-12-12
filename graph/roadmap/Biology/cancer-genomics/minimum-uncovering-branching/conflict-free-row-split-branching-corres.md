# Conflict-free row splits are minimum uncovering branchings

**Conflict-free row splits are minimum uncovering branchings** (Hujdurović, Husić, Milanič,
Rizzi and Tomescu 2018, Theorem 2.1, without its running times). Let `M` be a binary matrix with
finitely many rows and columns, `D_M` its containment digraph, and, for a branching `B` of `D_M`,
`U(B)` its set of `B`-uncovered pairs and `I(B)` its set of `B`-irreducible vertices.

1. Every branching `B` of `D_M` gives a conflict-free row split `M'` of `M` with exactly `|U(B)|`
   rows and exactly `|I(B)|` distinct rows.
2. Every conflict-free row split `M'` of `M` with `m'` rows gives a branching `B` of `D_M` with
   `|U(B)| ≤ m'` and `|I(B)|` at most the number of distinct rows of `M'`.
3. Consequently `γ(M) = β(M)` and `η(M) = ζ(M)`: the least number of rows of a conflict-free row
   split of `M` equals the least `|U(B)|` over the branchings `B` of `D_M`, and the least number
   of distinct rows of a conflict-free row split of `M` equals the least `|I(B)|`.
