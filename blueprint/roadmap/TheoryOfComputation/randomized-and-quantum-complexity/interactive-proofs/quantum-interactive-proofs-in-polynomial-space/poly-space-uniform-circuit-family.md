# Polynomial-space uniform circuit families

A family $(C_n)_{n \in \mathbb{N}}$ of flat
Boolean circuits, $C_n$ having $n$ inputs, is polynomial-space uniform when there are two
polynomial-space computable functions $S$ and $D$ on bitstrings such that, for every $n$:

* decoding $S(1^n)$ as a natural number (in binary) succeeds and returns the number of gates of
  $C_n$, where $1^n$ is the string of $n$ ones; so the extent of $C_n$, and hence its output
  gate (the last gate), is computed in space polynomial in $n$;
* for every gate index $j$ of $C_n$, decoding $D$ applied to the encoding of the pair $(1^n, j)$
  (the string of $n$ ones, followed by $j$ in binary) as a (gate kind, references) pair succeeds
  and returns the serial encoding of gate $j$ of $C_n$: its kind and the indices of the gates or
  inputs it reads.

When $C_n$ has at most $2^{p(n)}$ gates for a polynomial $p$, the gate count has $O(p(n))$ bits
and the input $(1^n, j)$ has length $O(n + p(n))$, so all of these are computed in space
polynomial in $n$.
