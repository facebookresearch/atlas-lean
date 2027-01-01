# The limiting Halton law and its singularity for shared factors

Let $d\ge1$ be an integer and let $b_1,\ldots,b_d\ge2$ be integers. Use the Halton points
$x_i=(\phi_{b_1}(i-1),\ldots,\phi_{b_d}(i-1))$ for $i\ge1$, with $\phi_b$ the radical
inverse in base $b$. Regard them as points of the closed cube $X=[0,1]^d$. Write $\lambda_d$
for Lebesgue measure on $X$.

There is a Borel probability measure $\mu$ on $X$ such that for any nonnegative integers
$s_N$, the empirical measures

$$
\mu_N=\frac1N\sum_{i=s_N+1}^{s_N+N}\delta_{x_i}\qquad(N\ge1)
$$

converge weakly to $\mu$ as $N\to\infty$. Here $\delta_x$ is the point mass at $x$, and weak
convergence means convergence of the integrals of every continuous real function on $X$.
The limit does not depend on the starting indices. Every coordinate marginal is uniform on
$[0,1]$. At any fixed digit depths $a_1,\ldots,a_d\ge0$, each
[compatible cell](compatible-digit-cells-for-halton-sequences-with-arbitrary-bases.md) has
$\mu$-mass $1/\operatorname{lcm}(b_1^{a_1},\ldots,b_d^{a_d})$, and each incompatible cell has
mass zero.

The following are equivalent:

1. The bases are pairwise coprime, a vacuous condition for $d=1$.
2. The limit $\mu$ equals $\lambda_d$.
3. The Halton sequence is uniformly distributed in $[0,1]^d$: for every subinterval $J$ of
   the cube, the proportion of the first $N$ points in $J$ tends to $\lambda_d(J)$.

If two distinct coordinates $j,k$ have $\gcd(b_j,b_k)>1$, then $\mu$ is singular with respect
to $\lambda_d$: a Borel set of Lebesgue measure zero has full $\mu$-mass. Moreover, the
positive-volume box with $j$th interval $[0,1/b_j)$, $k$th interval $[1/b_k,2/b_k)$ and all
other intervals $[0,1)$ contains no point of the sequence.

## Depends on

- [Halton sequence](halton-sequence.md)
- [Compatible digit cells for Halton sequences with arbitrary bases](compatible-digit-cells-for-halton-sequences-with-arbitrary-bases.md)
- [Star discrepancy](star-discrepancy.md), for uniform distribution by subintervals
- [Probability measure](../../../../Probability/foundations/probability-measures/is-probability-measure.md)
- [Point mass on a measurable set](../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md)
- [Law of a random element](../../../../Probability/foundations/probability-measures/probability-measure-map.md), for coordinate marginals
- [Lebesgue measure on Euclidean space](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-on-rn.md)
- [Separation by a measurable set](../../../../MeasureTheory/absolute-continuity-densities/mutually-singular-measures/separation-by-a-measurable-set.md), for mutual singularity

## Proof depends on

- [Continuous integral representation of a positive compact functional](../../../../MeasureTheory/integration/compact-riesz-representations/integral-continuous-riesz-measure.md)
- [Positive Riesz total mass equals the functional at one](../../../../MeasureTheory/integration/compact-riesz-representations/continuous-riesz-measure-real-univ.md)
- [Finite measures are determined by integrals of bounded continuous functions](../../../../MeasureTheory/measures/regular-measures/measures-determined-by-continuous-integrals.md)
- [Portmanteau lower bound on open sets](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-lower-bound-on-open-sets.md)
- [Portmanteau upper bound on closed sets](../../../../MeasureTheory/measures/space-of-probability-measures-on-a-polish-space/portmanteau-upper-bound-on-closed-sets.md)
- [Lebesgue measure of a half-open box](../../../../MeasureTheory/lebesgue-measure/lebesgue-measure-on-euclidean-spaces/lebesgue-measure-of-a-half-open-box.md)
- [The lcm of pairwise coprime natural numbers is their product](../../../../Algebra/divisibility-and-gcd/finite-lcms-and-rational-denominators/coprime-natural-numbers.md)
- [Star discrepancy of the Halton sequence](halton-sequence-star-discrepancy.md), for the coprime case in dimension at least two
- [Star discrepancy of the van der Corput sequence](van-der-corput-sequence-star-discrepancy.md), for dimension one

## Expansion

Separate existence of the weak limit from identification of the cell masses. Include the
faces at zero and one in the boundary check. For shared factors, distinguish a single missed
box from a set of full limiting mass and zero volume.

## Sources

- H. Faure, P. Kritzer and F. Pillichshammer, From van der Corput to modern constructions of sequences for quasi-Monte Carlo rules, *Indagationes Mathematicae* 26 (2015), 760–822, [author version](https://arxiv.org/abs/1506.03764v1): §4.2, Theorem 45, p. 51 (not read; unverified), for the uniform-distribution criterion.
- The limiting law, its cell masses and the singularity assertion are derived here.
