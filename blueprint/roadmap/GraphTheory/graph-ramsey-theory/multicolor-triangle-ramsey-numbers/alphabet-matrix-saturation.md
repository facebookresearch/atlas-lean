# Alphabet matrix saturation

This definition is stated as defined in OpenAI's ten-proofs formal development at revision 94bc0feb, which is unrefereed. Write $[k]=\{0,\ldots,k-1\}$, with $[0]=\varnothing$. For natural numbers $H,m,s$, the columns are *all* words of length $m$ on the alphabet $[H]$. A matrix is a function $A:[s]\times[H]^m\to[H]$.

The matrix is **saturated** if, for every set $T\subseteq[H]^m$ of exactly $m+1$ distinct columns, there is a row $r\in[s]$ such that

$$
\{A(r,z):z\in T\}=[H].
$$

The row may depend on $T$, but the same row must display every symbol; one cannot choose a different row for each symbol.

## Sources

- [Claimed statement: `IsSaturated` and `RowCovers`](https://github.com/openai/ten-proofs/blob/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6/MulticolorTriangleRamsey.lean#L1562-L1571)
