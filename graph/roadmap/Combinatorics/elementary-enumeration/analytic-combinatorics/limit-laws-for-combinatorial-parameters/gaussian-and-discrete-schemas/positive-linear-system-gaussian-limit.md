# Gaussian limit law for a marked positive rational system

Let $F(z,u)$ be analytic at $(0,0)$ with nonnegative coefficients, and suppose that $F$ is the first entry of a column $Y=(Y_1,\ldots,Y_m)^{\mathsf T}$ satisfying $Y=V+TY$, where every entry of the $m\times m$ matrix $T(z,u)$ and of the column $V(z,u)$ is a polynomial in $z,u$ with nonnegative coefficients. Assume $T(0,1)=0$, so that $T(z,1)$ is the [transfer matrix](../../rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/transfer-matrix-of-a-sized-graph.md) of the sized graph with one edge of size $k$ from $i$ to $j$, of weight $c$, for each monomial $cz^k$ with $c>0$ of $T_{ij}(z,1)$. Assume that this sized graph is [irreducible and aperiodic](../../rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/irreducible-aperiodic-sized-graph.md) and that $V(z,1)$ is not identically zero.

Let $\rho$ be the least positive zero of $\det(I-T(z,1))$, and suppose that the solution $\rho(u)$ of $\det(I-T(\rho(u),u))=0$ with $\rho(1)=\rho$ is analytic at $u=1$. Suppose the variability condition $v\bigl(\rho/\rho(u)\bigr)>0$ holds, with $v$ the [analytic variance](analytic-mean-and-variance.md).

**Theorem.** For all large $n$ the coefficient $[z^n]F(z,1)$ is positive. The law with [probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md) $[z^n]F(z,u)/[z^n]F(z,1)$ has mean and variance $O(n)$, with positive variance for large $n$, and after exact standardisation its distribution function is $\Phi(x)+O(n^{-1/2})$ uniformly in real $x$, where $\Phi$ is the [standard normal distribution function](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md).

## Expansion

The source's proof writes $F=B/C$ with $C(z,u)=\det(I-T(z,u))$ and a polynomial $B$ that does not vanish near $(\rho,1)$, and states that the variability condition is then sufficient for a Gaussian limit by the meromorphic schema. That schema also requires the non-degeneracy condition $\partial_uC(\rho,1)\ne0$ (Theorem IX.9(ii), p. 656), which the source's proof does not establish for the positive system. A good expansion adds a settling source for this condition.

## Depends on

- [Transfer matrices of sized graphs](../../rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/transfer-matrix-of-a-sized-graph.md)
- [Irreducible and aperiodic sized graphs](../../rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/irreducible-aperiodic-sized-graph.md)
- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Dominant simple pole of a positive linear system](../../rational-and-meromorphic-asymptotics/walks-and-transfer-matrices/positive-linear-system-dominant-pole.md)
- [Normal convergence from a moving simple pole](meromorphic-parameter-normal-limit.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§IX.6, (50)–(51), the paragraphs after them and Theorem IX.10, printed pp. 664–665; Theorem IX.9, printed p. 656](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
