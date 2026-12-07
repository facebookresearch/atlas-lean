# A diagonal matrix $\mathrm{diag}(a, a^{-1})$ as a product of four transvections

Let
$p \neq q$ be indices and $a \in F^\times$. The diagonal matrix with $a$ in position $p$,
$a^{-1}$ in position $q$ and $1$ elsewhere is

$$(1 + \tfrac{1-a}{a} e_{qp})(1 + e_{pq})(1 + (a - 1) e_{qp})(1 - a^{-1} e_{pq}),$$

with `Matrix.transvection i j c` $= 1 + c\, e_{ij}$: four transvection matrices, hence at most four
elementary transvections after omitting identity factors (for $a = 1$ the first and third factors
are the identity).

## Sources

- K. Conrad, *Simplicity of $\mathrm{PSL}_n(F)$*, expository note, <https://kconrad.math.uconn.edu/blurbs/grouptheory/PSLnsimple.pdf>, §3, proof of Theorem 3.3, p. 4, the factorization of $\begin{pmatrix} a & 0 \\ 0 & 1/a \end{pmatrix}$, here on the coordinates $p, q$.
