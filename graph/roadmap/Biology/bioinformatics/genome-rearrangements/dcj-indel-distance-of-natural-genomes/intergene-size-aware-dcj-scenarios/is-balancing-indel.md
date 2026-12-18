# Is Balancing Indel

Line 7 of Algorithm 1: all cycles of the breakpoint graph of `g` and `h` are trivial
(`G = H`), and the indel from `g` to `g'` balances the trivial cycle of an adjacency `ab` of size
`w₁(ab) ≠ w₂(ab)`, by giving it the size `w₂(ab)`, which the code `o` records (an indel of size
`|δ| = |w₁(ab) - w₂(ab)|`).
