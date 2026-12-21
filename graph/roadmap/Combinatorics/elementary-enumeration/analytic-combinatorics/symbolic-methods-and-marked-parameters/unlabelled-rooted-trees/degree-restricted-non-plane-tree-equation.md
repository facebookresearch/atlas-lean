# Functional equation of degree-restricted rooted non-plane trees

Let $\Omega\subseteq\mathbb Z_{\ge0}$ be a finite set with $0\in\Omega$, and let $U(z)=\sum_{n\ge1}U_nz^n\in\mathbb Q[[z]]$, where $U_n$ is the number of $\Omega$-restricted rooted non-plane trees with $n$ vertices. Computing in $\mathbb Q[v][[z]]$, with the exponential formal and $[v^\omega]$ taken in every coefficient of the power series in $z$,

$$U(z)=z\sum_{\omega\in\Omega}[v^\omega]\exp\Big(\sum_{r\ge1}\frac{v^r}{r}\,U(z^r)\Big).$$

The right-hand side is $z$ times a polynomial with rational coefficients, determined by $\Omega$, in finitely many of the series $U(z),U(z^2),U(z^3),\ldots$.

## Depends on

- [Degree-restricted rooted non-plane trees](degree-restricted-non-plane-tree.md)
- [Counting sequence of a combinatorial class](../ordinary-symbolic-method/counting-sequence.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Root decomposition of rooted non-plane trees](non-plane-tree-root-decomposition.md)
- [Counting series of multisets with a fixed number of members](fixed-cardinality-multiset-ogf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.5.2, Proposition I.6, equation (74), and its proof, p. 71](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§I.6.1, Theorem I.3 (multiset case), p. 84](https://ac.cs.princeton.edu/home/AC.pdf).
