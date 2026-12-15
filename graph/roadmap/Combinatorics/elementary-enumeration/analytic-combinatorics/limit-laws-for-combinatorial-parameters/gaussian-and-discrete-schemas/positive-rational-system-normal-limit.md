# Normal convergence for a marked positive rational system

Let $F(z,u)$ be the first entry of a finite column $Y$ satisfying $Y=V+TY$. Assume that $F$ is analytic at $(0,0)$ with nonnegative coefficients, that all entries of $T,V$ are polynomials with nonnegative coefficients, and that $V(z,1)$ is not identically zero. Work in the positive-edge-size case $T(0,1)=0$. In the directed graph of $T(z,1)$, each positive monomial coefficient at degree $k$ represents an edge of size $k$. Require strong connectivity, at least one nonempty closed walk, and gcd $1$ for the total sizes of those walks.

Take $\rho$ to be the least positive zero of $\det(I-T(z,1))$ and $\rho(u)$ its analytic continuation as a root of $\det(I-T(z,u))$, with $\rho(1)=\rho$. Suppose $v(u\mapsto\rho/\rho(u))>0$. For all large $n$, the unmarked coefficient is positive. The law with PGF $[z^n]F(z,u)/[z^n]F(z,1)$ has mean and variance $O(n)$, with positive variance for large $n$. After exact standardisation its CDF is $\Phi(x)+O(n^{-1/2})$ uniformly in real $x$.

## Expansion

Missing: the sized-graph determinant and pole noncancellation steps for the positive system (Corollary V.1 and Notes V.42–V.44, p. 358; pp. 664–665).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Uniform coefficient extraction at a moving simple pole](uniform-coefficient-extraction-at-a-moving-simple-pole.md)
- [Quantitative normal convergence for quasi-powers](quasi-power-normal-limit.md)
- [Perron–Frobenius theorem for primitive nonnegative matrices](../../../../../LinearAlgebra/special-matrices/nonnegative-matrices-and-perron-frobenius-theory/perron-frobenius-theorem/perron-frobenius-for-primitive-nonnegative-matri.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Eqs. (50)–(51), surrounding positivity requirements and Theorem IX.10, pp. 664–665; §V.6.1–2, Definition V.7, relay construction, Corollary V.1 and Notes V.42–V.44, pp. 356–358](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [OpenPartialHomeomorph.hasFPowerSeriesAt_symm for the triangular inverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Analytic/Inverse.lean).
