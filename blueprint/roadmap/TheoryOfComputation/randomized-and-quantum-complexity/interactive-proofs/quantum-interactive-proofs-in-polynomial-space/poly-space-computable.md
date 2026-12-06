# Polynomial-space computable functions

A function $f$ from bitstrings to bitstrings is
polynomial-space computable when there are a natural number $d$ and a time bound
$t : \mathbb{N} \to \mathbb{N}$ such that some multi-tape Turing machine with binary alphabet and
finitely many states, on every bitstring input $x$, halts with output $f(x)$ within $t(|x|)$
steps and visits at most $|x|^d + d$ work-tape cells in total. This is the polynomial-space
counterpart of `LogSpaceComputable`.
