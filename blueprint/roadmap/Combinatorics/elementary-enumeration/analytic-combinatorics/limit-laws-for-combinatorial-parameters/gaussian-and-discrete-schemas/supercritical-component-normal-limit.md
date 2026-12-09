# Component-count limits for supercritical compositions

Let $g,h$ be power series with nonnegative coefficients and radii $R_g,R_h>0$. Assume $g$ is meromorphic in a disk larger than $|w|\le R_g$, with a single pole there, simple at $R_g$. Suppose $h(0)=0$, the radial limit at $R_h$ exceeds $R_g$, and the positive support of $h$ has gcd $1$ and contains at least two sizes.

Let $a\in(0,R_h)$ solve $h(a)=R_g$, and let $b(u)$ be the analytic solution of $u h(b(u))=R_g$ with $b(1)=a$. Set $F(z,u)=g(uh(z))$ and $B(u)=a/b(u)$. For large $n$ the coefficient $[z^n]F(z,1)$ is positive. The law for the total number of components has PGF $[z^n]F(z,u)/[z^n]F(z,1)$, mean $nm(B)+O(1)$, and variance $nv(B)+O(1)$ with positive leading coefficient. After exact standardisation its CDF is $\Phi(x)+O(n^{-1/2})$ uniformly in real $x$.

## Expansion

Missing: the analytic inverse at the crossing and the strict positivity of the variance slope for the stated support (Proposition IX.6, pp. 650–652).

## Depends on

- [Probability generating function](../../../../../Probability/characteristic-functions/probability-generating-functions/pgf.md)
- [Standard normal CDF](../../../../../Probability/central-limit-theorems/berry-esseen-theorem/kolmogorov-distance/normal-cdf.md)
- [Logarithmic mean and variance coefficients](analytic-mean-and-variance.md)

## Proof depends on

- [Normal convergence from a moving simple pole](meromorphic-parameter-normal-limit.md)
- [Location and order of the first poles of a supercritical sequence](../../rational-and-meromorphic-asymptotics/poles-and-periodicity/supercritical-sequence-poles.md)

## Sources

This formulation uses the pole equation from the proof of Proposition IX.6 with the positive-support condition for the crossing in Theorem V.1; it does not assume strict decrease of $|h|$ away from the positive axis.

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§IX.6, Proposition IX.6, Eq. (34) and normalized uniform coefficient estimate, pp. 650–652; Theorem IX.9, Eq. (37), p. 656; §V.2.2, Theorem V.1 (sequence-case check), pp. 294–295; §IV.7.1, Lemma IV.2, p. 275; §IV.6, Lemma IV.1 and its equality case, pp. 266–267](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [Proposition III.1, Eqs. (8)–(9), p. 157; §IX.1, horizontal coefficient series and its normalisation, p. 617](https://ac.cs.princeton.edu/home/AC.pdf).
- Pinned Mathlib implementation inputs: [AnalyticAt.analyticAt_localInverse](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/Calculus/InverseFunctionTheorem/Analytic.lean).
