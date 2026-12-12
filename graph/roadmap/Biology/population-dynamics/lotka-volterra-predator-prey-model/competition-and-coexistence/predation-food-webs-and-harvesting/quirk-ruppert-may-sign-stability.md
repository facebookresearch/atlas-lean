# Quirk-Ruppert-May theorem on qualitative (sign) stability of community matrices

The sign pattern of a community matrix can force stability regardless of magnitudes: with negative self-regulation, sign stability is equivalent to opposite-signed pairwise interactions and no longer cycles.

Call a real $n \times n$ sign pattern $S$ sign stable if every real matrix $A$ with $\operatorname{sign}(a_{ij}) = s_{ij}$ for all $i, j$ has all eigenvalues in the open left half-plane. Its interaction digraph has an edge $i \to j$ whenever $s_{ij} \ne 0$, $i \ne j$.

**Theorem (Quirk and Ruppert, 1965; May, 1973).** If every diagonal entry of $S$ is negative, then $S$ is sign stable if and only if $s_{ij}s_{ji} \le 0$ for all $i \ne j$ and the digraph has no cycle of length at least $3$. In general the following conditions are necessary (but not sufficient) for sign stability:

$$
s_{ii} \le 0 \ \forall i,\ \ s_{ii} < 0 \ \text{for some } i,\ \ s_{ij}s_{ji} \le 0 \ (i \ne j),\ \ \text{no cycles of length} \ge 3,\ \ \det A \not\equiv 0.
$$

Hence a food web whose community matrix has strictly negative diagonal, opposite-signed pairwise effects and no cycles of length at least three is stable irrespective of interaction strengths. With some zero diagonal entries the necessary conditions are not sufficient: the direct sum of $(-1)$ and $\begin{pmatrix} 0 & 1 \\ -1 & 0 \end{pmatrix}$ satisfies them but has eigenvalues $\pm i$.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz criterion for 2×2 matrices](../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's direct method and Lyapunov's instability theorem](../../../../../Analysis/ordinary-differential-equations/lyapunov-s-direct-method/lyapunov-s-direct-method-and-lyapunov-s-instability-theorem.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Sign patterns, community matrices and the interaction digraph.
2. Necessity of the conditions via the coefficients of the characteristic polynomial.
3. Sufficiency when all diagonal entries are negative, by a positive diagonal similarity making the matrix stable, and the counterexample with zero diagonal.

## Sources

- [J. Quirk and R. Ruppert, *Qualitative economics and the stability of equilibrium*, Rev. Econ. Stud. 32 (1965), 311-326](https://doi.org/10.2307/2295838)
- [R. M. May, *Qualitative stability in model ecosystems*, Ecology 54 (1973), 638-641](https://doi.org/10.2307/1935352)
