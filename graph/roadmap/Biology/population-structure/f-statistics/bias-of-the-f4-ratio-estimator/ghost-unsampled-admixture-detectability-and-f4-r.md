# Ghost admixture: a nonzero f4, a positive f3 and a biased f4 ratio

There is an explicit [drift model](../patterson-s-f-statistics/drift-model.md) with an unsampled donor in which the sampled populations violate a specified quartet null, have a positive target f3, and give an f4 ratio different from the donor proportion. These are population-statistic identities, not a finite-sample significance test or unique identification of the donor.

## Construction

Take a root with three outgoing branches: an outgroup leaf edge $e_O$ to $O$, an edge $a$ to $u$, and an edge $g$ to $h$. From $u$ come $Z$ along $e_Z$ and $v$ along $b$; from $v$ come $Y$ along $e_Y$ and an unsampled $X'$ along $e_X$. From $h$ come sampled $B$ along $e_B$ and $k$ along $g_2$; from $k$ come sampled $A$ along $e_A$ and the unsampled donor $G$ along $g_3$. Thus $G$ branches outside the $X',Y,Z$ subtree. Let every edge have length $1$ except $\ell_{e_O}=2$. The sampled $X$ is the mixture of $G$ and $X'$ with donor proportion $\alpha=3/10$, without subsequent drift.

Writing a sum of edge names for its path-indicator vector, the weights are

$$w_Y=a+b+e_Y,\quad w_Z=a+e_Z,\quad w_{X'}=a+b+e_X,\quad w_B=g+e_B,$$

$$w_A=g+g_2+e_A,\quad w_G=g+g_2+g_3,\quad w_O=e_O,\quad w_X=\alpha w_G+(1-\alpha)w_{X'}.$$

This is an actual square-integrable model: on the uniform space of twelve independent signs, use ten signs as the unit-length increments and the sum of the remaining two signs as the increment on $e_O$. Distinct edge increments are orthogonal, and their second moments are exactly the assigned lengths. Add any constant common root frequency. The raw model is real-valued; a bounded-frequency version uses root $1/2$ and divides every increment by $8$. Every ancestral and sampled frequency then lies in $[1/8,7/8]$, all drift lengths and f-statistics are divided by $64$, and the ratio is unchanged.

## Exact statistics and interpretation

The [f3](../patterson-s-f-statistics/f3-freq.md) and [f4](../patterson-s-f-statistics/f4-freq.md) drift formulas give, for the unscaled lengths,

$$f_4(X,Y;Z,O)=-\alpha=-\frac{3}{10},\qquad f_3(X;Y,Z)=6\alpha^2-3\alpha+1=\frac{16}{25}.$$

At $\alpha=0$, $X=X'$ and the $XY\mid ZO$ quartet has f4 equal to zero. The displayed nonzero value is a signal against that specified null without sampling $G$. It does not identify the donor, the direction of gene flow, or admixture uniquely among all demographic models. The positive f3 supplies no negative-f3 certificate with these references; it does not assert that every three-population analysis must fail.

For the proxy ratio, direct calculation gives

$$f_4(A,O;G,Y)=2,\quad f_4(A,O;B,Y)=1,\quad f_4(A,O;X',Y)=0.$$

$$f_4(A,O;X,Y)=2\alpha,\qquad f_4(A,O;X,Y)/f_4(A,O;B,Y)=3/5=2\alpha.$$

The proxy equality required for [ratio identification](../patterson-s-f-statistics/f4-ratio.md) fails even though the denominator is nonzero.

## Depends on

- [Admixture-graph drift model](../patterson-s-f-statistics/drift-model.md)
- [Population frequencies in the drift model](../patterson-s-f-statistics/freq.md)
- [f2 statistic](../patterson-s-f-statistics/f2.md)
- [f3 statistic](../patterson-s-f-statistics/f3.md)
- [f4 statistic](../patterson-s-f-statistics/f4.md)
- [Boolean cube](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/bool-cube.md)
- [Sign of a Boolean coordinate](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/cube-val.md)
- [Law of independent fair coins](../../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/fair-law.md)

## Proof depends on

- [The fair law is uniform](../../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/fair-law-eq-uniform-on.md)
- [Independence of the coordinate bits](../../../../ComputerScience/randomized-algorithms/probabilistic-analysis-tools/i-indep-fun-fair-law.md)
- [Independence under coordinatewise measurable maps](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Uniform average on the Boolean cube](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/expect-eq-sum-div-two-pow.md)
- [Coordinate signs as singleton characters](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/fourier-analysis-on-the-boolean-cube/cube-chi-singleton.md)
- [Orthogonality of the cube characters](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/sum-cube-chi-mul-cube-chi-eq-ite.md)
- [Absolute value of each sign](../../../../Analysis/harmonic-analysis/discrete-fourier-analysis/influences-and-the-noise-operator-on-the-boolean/abs-cube-val.md)
- [Frequencies of mixtures with no private drift](../abba-baba-test-and-f-statistic-estimators/freq-eq-sum-of-weight-eq-sum.md)
- [f2 in the drift model](../patterson-s-f-statistics/f2-freq.md)
- [f3 in the drift model](../patterson-s-f-statistics/f3-freq.md)
- [f4 in the drift model](../patterson-s-f-statistics/f4-freq.md)
- [Zero f4 for edge-disjoint paths](../patterson-s-f-statistics/f4-eq-zero-of-disjoint.md)
- [Negative f3 as a certificate of nonbinary target weights](../negative-f3-as-a-test-of-admixture/exists-weight-ne-zero-ne-one-of-f3-neg.md)
- [Affine mixtures in the first argument of f4](../abba-baba-test-and-f-statistic-estimators/f4-affine-combination-2.md)
- [Exchanging the two pairs in f4](../patterson-s-f-statistics/f4-comm-pairs.md)
- [Reversing the second pair in f4](../patterson-s-f-statistics/f4-swap-right.md)
- [Equality of f4 contrasts from a vanishing f4](f4-sister-iff-f4-eq-zero.md)
- [Bias factor of the f4 ratio in the drift model](f4-ratio-eq-mul-div.md)
- [When the f4 ratio equals the admixture proportion](f4-ratio-eq-iff.md)
- [f4-ratio estimation of the admixture proportion](../patterson-s-f-statistics/f4-ratio.md)

## Expansion

The general identities leave a joint verification for this particular graph.
A proof must use the same twelve signs for the edge moments, the bounds at
all vertices after rescaling, and the statistics at both scales.

## Sources

The explicit graph, its numerical statistics and the bounded realization are derived here.

- M. Lipson, *Applying f4-statistics and admixture graphs: theory and examples*,
  Molecular Ecology Resources 20 (2020), 1658–1667,
  [author manuscript PMC11563031.1](https://pmc.ncbi.nlm.nih.gov/articles/PMC11563031/):
  for the f-statistic definitions and conventions for mixtures and path overlaps,
  XML paragraphs P4–P7 (including display FD2) and Figure 1 caption (not read; unverified);
  for quartet ambiguity, proxy choice and the negative-f3 test,
  XML paragraphs P9–P11 and P24–P25 (not read; unverified).
- The mathlib Community, *mathlib4*, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  [`MeasureTheory.MemLp.of_discrete`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Function/LpSeminorm/Basic.lean#L1019-L1021)
  and [`MeasureTheory.integral_fintype`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Integral/Bochner/SumMeasure.lean#L206-L210)
  for square integrability and integration on the finite sign space.
- N. Patterson et al., *Ancient admixture in human history*, Genetics 192 (2012), 1065–1093, <https://pmc.ncbi.nlm.nih.gov/articles/PMC3522152/>, sections on the three-population test, D-statistics and f4-ratio estimation, especially equations (4)–(5) (not read; unverified).
