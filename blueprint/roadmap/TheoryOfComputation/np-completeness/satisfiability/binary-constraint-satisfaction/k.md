# Stacks of the BINARY CSP emitter

The machine has eight stacks of its own and a copy of
each of the fifteen stacks of the SUBSET-SUM emitter: the input $X$ and the output $O$; $N$, which
holds the number $n$ of vertices; $U$ and $V$, which hold the endpoints of the current edge; the
scratch stacks $H_c$ and $S_c$ of their comparison; $Z$, which accumulates the frames of the
finished constraints in reverse; and, for each stack $k$ of the SUBSET-SUM emitter, the copy
$\mathrm{un}(k)$, on which the embedded unary-to-binary conversion runs.
