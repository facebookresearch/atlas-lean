# One generation of neutral haploid sampling

Let $N\ge1$ copies form a generation, of which a fixed set of $a$ copies is marked, $0\le a\le N$. Let $M\ge1$ offspring choose their parents independently, each [uniformly](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md) among the $N$ copies, and let each offspring inherit the mark or lack of a mark of its parent. Let $A$ be the number of marked offspring and $Y=A/M$ their fraction. Then:

1. $A$ has the binomial law with parameters $M$ and $a/N$: $\mathbb P(A=n)=\binom Mn(a/N)^n(1-a/N)^{M-n}$ for $0\le n\le M$;
2. $\mathbb E[Y]=a/N$;
3. for each copy $c$ of the parent generation, all $M$ offspring choose $c$ with probability $N^{-M}$, and then $Y\in\{0,1\}$; so $\mathbb P(Y\in\{0,1\})\ge N^{-M}$, which is at least $B^{-B}$ if $N,M\le B$;
4. if $a=0$ then $Y=0$, and if $a=N$ then $Y=1$.

The two generation sizes $N$ and $M$ need not agree.

## Depends on

- [Uniform distribution on a finite set of copies](../../../../Probability/distributions/discrete/discrete-uniform-distribution/uniform-fintype.md)
- [Independent parent choices](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Probability of sampling from the marked set](../../../../Probability/distributions/discrete/discrete-uniform-distribution/to-measure-uniform-fintype-apply.md)
- [Independence of functions of the parent choices](../../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Binomial law of a sum of independent Bernoulli variables with the same parameter](../../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/poisson-binomial-distribution/poisson-binomial-law/bernoulli-sum-pmf-iid.md)
- [Mean of the binomial law](../../../../Probability/distributions/discrete/poisson-laws-and-binomial-thinning/lintegral-nat-cast-binomial.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- J. Felsenstein, *Theoretical Evolutionary Genetics*, University of Washington (December 2019), §VI.4, pp. 256–257, (VI-9), for haploid sampling, as background.
- The statement in this form and its proof are derived here.
