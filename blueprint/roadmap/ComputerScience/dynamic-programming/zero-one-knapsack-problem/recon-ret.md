# Correctness of the reconstruction

On a table whose cells are the exact minimum weights,
for $k \le n$, $p \le P$ and a witness vector of length $n$, the walk back from row $k$ adds the
true value of `walk` to the running value and sets exactly the bits of the indices that `walk`
selects.
