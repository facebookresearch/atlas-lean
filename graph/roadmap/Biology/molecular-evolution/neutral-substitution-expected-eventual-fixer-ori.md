# Expected origin flux of eventual neutral fixers

Consider neutral haploid Wright–Fisher copying with deterministic integer
sizes $1\le M_t\le\bar M$. Conditional on generation $t$, each of the
$M_{t+1}$ copies chooses a parent independently and uniformly among the
$M_t$ copies. Each copy at generation $t$ acquires a new, distinct-site
mutation with probability $u\in[0,1]$, independently of the copying
randomness. There is no recurrent or back mutation at that site, and
mutations are neutral, so they do not change the copying law.

For a mutation born in one copy at $t$, finite-time fixation has probability
$1/M_t$. Thus the number $A_t$ of mutations born at $t$ that eventually
fix satisfies

$$\mathbb E A_t=M_tu\frac1{M_t}=u.$$

This is an **origination** flux, not a count of substitutions completed
in that calendar generation. Constant size recovers the canonical
[Wright–Fisher fixation probability](../population-genetics/wright-fisher-markov-chain/measure-real-exists-eq-last.md).

## Background

- [Constant-size fixation probability](../population-genetics/wright-fisher-markov-chain/measure-real-exists-eq-last.md)

## Depends on

- [Conditional distribution of the parent choices](../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/regular-conditional-distribution.md)
- [Uniform distribution on the parental copies](../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Independence of choices, and of mutation events from the copying process](../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/independence-sigma-fields.md)
- [Bernoulli indicator of a mutation birth](../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/is-bernoulli-rv.md)
- [Expected value of a random variable](../../Probability/foundations/laws-of-random-variables-and-identical-distribut/expectation/expectation-random-variable.md)

## Proof depends on

- [Absorption delay and fixation probability for a marked lineage at bounded, varying sizes](origination-fixation-dynamics/mutation-rates-and-generation-time/neutral-fixation-at-bounded-varying-sizes.md)
- [Expectation of a sum of indicators](../../Probability/laws-of-large-numbers/strong-law-of-large-numbers/indicator-sums/integral-partial-sum-indicators.md)

## Expansion

The remaining step is to describe each potential origin by two events:
a mutation occurs in that copy, and its descendants eventually occupy
the whole population. The second event must be defined from the parent
choices even when $u=0$.

For the unbounded-size example, write $X_v$ for the frequency of the
mutation in generation $v$ and $X_\infty$ for its almost-sure limit.
The example uses the [binomial variance](../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/binomial-distribution/variance-of-has-law-binomial.md),
[orthogonality of martingale increments](../../Probability/martingales/square-integrable-martingales/integral-sub-mul-eq-zero.md)
and [almost-sure martingale convergence](../../Probability/martingales/martingale-convergence-theorems/exists-ae-tendsto-of-pos-part-bdd-2.md).

Boundedness of the sizes matters. For $M_v=2^v$, starting at
$X_s=1/2$ gives
$\mathbb E[(X_\infty-1/2)^2]\le\sum_{v>s}(4M_v)^{-1}=2^{-s-2}$
by orthogonality of martingale increments. Thus
$\mathbb P(X_\infty\in\{0,1\})\le2^{-s}$.
A new mutation at generation $s=1$ has frequency $1/2$ already, so it
has probability at least $1/2$ of an interior limiting frequency.
Martingale convergence alone does not imply absorption.
A separate extension would replace bounded sizes by
$\sum_v1/M_v=\infty$ and prove fixation **in the limit** using
heterozygosity decay; that extension and a finite-hitting-time conclusion
are not asserted here.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (2019 edition), <https://felsenst.github.io/pgbook/pgbook.pdf>, Section VI.5, "Rate of substitution of alleles" (the prospective argument: $2Nu$ new neutral mutants, each fixed with probability $1/(2N)$, give rate $u$). The varying-size form is derived above.
- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (December 2019): [§VI.5, pp. 260–261, (VI-17)–(VI-19)](https://felsenst.github.io/pgbook/pgbook.pdf#page=278) concerns frequency and fixation at constant size. The convention of counting mutations by their generation of origin and tracking descent despite later mutations is in [§VII.2, p. 288](https://felsenst.github.io/pgbook/pgbook.pdf#page=306). The bounded, varying-size flux and the example with doubling sizes are derived here.
