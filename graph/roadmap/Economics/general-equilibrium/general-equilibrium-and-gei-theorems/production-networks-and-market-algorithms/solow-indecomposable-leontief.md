# Solow strict positivity for indecomposable Leontief systems

For a productive indecomposable input-output matrix the Leontief inverse has strictly positive entries, so any nonzero nonnegative final demand requires strictly positive gross output of every good.

**Setting.** Let $A\in\mathbb{R}^{n\times n}$, $n\ge 1$, be nonnegative and productive, so $\rho(A)<1$ and $(I-A)^{-1}=\sum_{t\ge 0}A^t$. Write $d>0$ for $d\ge 0$ with $d\ne 0$, and $M\gg 0$ for a matrix with all entries positive.

**Theorem (Solow 1952).** If $A$ is indecomposable then

$$
(I-A)^{-1}\gg 0,
$$

so for every final demand $d>0$ the unique solution $x=(I-A)^{-1}d$ of the Leontief system satisfies $x\gg 0$. Conversely, for $n\ge 2$, if $(I-A)^{-1}\gg 0$ then $A$ is indecomposable. Moreover the Perron root $\rho(A)$ has a strictly positive eigenvector.

**Proof sketch.** The $(i,j)$ entry of $A^t$ is positive exactly when there is a chain of length $t$ from $i$ to $j$ with positive coefficients. Indecomposability provides such a chain of some length for every $i\ne j$, and the $t=0$ term covers $i=j$, so each entry of $\sum_tA^t$ is positive. For the converse, if a nonempty proper set $J$ has no chain from some $i\in J$ to some $j\notin J$, that entry of every $A^t$, and hence of the inverse, vanishes. The Perron statement follows from Perron-Frobenius for irreducible matrices.

## Depends on

- [Productive input-output matrix](productive-input-output-matrix.md)

## Proof depends on

- [Hawkins-Simon productivity condition](hawkins-simon-productivity.md)

## Sources

- Solow, R. (1952). [On the structure of linear models, *Econometrica* 20, 29-46](https://doi.org/10.2307/1907805).
