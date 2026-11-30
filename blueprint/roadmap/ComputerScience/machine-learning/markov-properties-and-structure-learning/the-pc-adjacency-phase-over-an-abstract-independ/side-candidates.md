# Candidate conditioning sets from one side

In the PC algorithm, the candidate conditioning sets of size $d$ for testing nodes $i$ and $j$ from the side of node $u$: all $d$-element subsets of the current neighbours of $u$ other than $i$ and $j$, listed as `List.sublistsLen d` of those neighbours taken in increasing index order (for $d = 1$ this lists them in decreasing index order).
