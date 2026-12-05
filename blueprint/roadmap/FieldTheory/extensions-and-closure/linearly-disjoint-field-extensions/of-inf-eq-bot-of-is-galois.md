# Linear disjointness from a Galois extension

Let `A` and `B` be intermediate fields of
`E / F`, with `A / F` Galois, not necessarily finite, and `B / F` finite, such that `A ⊓ B = ⊥`.
Then `A` and `B` are linearly disjoint over `F`. For finite `A` this is Mathlib's
`IntermediateField.LinearDisjoint.of_inf_eq_bot`, which follows from the degree formula of Milne,
*Fields and Galois Theory* (v5.10), Corollary 3.20; the general case reduces to it because a
Galois extension is a directed union of finite Galois extensions (ibid., §7, p. 95).
