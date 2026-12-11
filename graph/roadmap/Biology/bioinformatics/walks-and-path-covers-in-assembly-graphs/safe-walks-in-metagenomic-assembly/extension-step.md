# Omnitig extension step with a reachability oracle

A computation in Cslib's cost monad
`TimeM` that queries the oracle `reach` once for the head of each entry of the list `out`, at a
cost of one tick per query and no other cost, and returns `some g` when exactly one entry of `out`
has a successful query and that entry is `g`, and `none` otherwise.

## Sources

- M. Cairo, R. Rizzi, A. I. Tomescu and E. C. Zirondelli, *Genome assembly, from practice to theory: safe, complete and linear-time*, arXiv:2002.10498v3, the function `RightExtension` of Algorithm 1 and Algorithm 4 (`IsOmnitigRightExtension`). Their candidates are all the arcs that leave the end of the omnitig, including its first arc `f` when `f` leaves that end; here the candidates are the entries of `out`.
