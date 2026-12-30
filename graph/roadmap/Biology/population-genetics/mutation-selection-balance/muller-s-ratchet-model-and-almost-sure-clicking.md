# Almost-sure repeated clicking of a finite mutation ratchet

Fix an integer $N\ge 1$, real numbers $0\le s<1$ and $U>0$, and any $N$
initial nonnegative integer mutation loads. In each generation, given the
past, each of the $N$ children independently chooses a parent with probability
proportional to $(1-s)^k$ for a parent of load $k$. It inherits that parent's load
and adds an independent Poisson count of mean $U$, independent of the past
and the parent choices. There is no recombination, back mutation or
compensatory mutation.

The minimum load $K_{\min}(t)$ is nondecreasing on every path. Almost surely,
from every generation the wait until the next click is finite:

$$\mathbb P\bigl(\forall n\ge 0,\ \exists t\ge n:\ K_{\min}(t+1)>K_{\min}(t)\bigr)=1,$$

where $n,t$ are integers. Thus clicks occur infinitely often and
$K_{\min}(t)\to\infty$ almost surely. This includes the neutral case $s=0$.

## Depends on

- [Inheritance and mutation in the finite ratchet](ratchet-loads.md)

## Proof depends on

- [Poisson probability](../../../Probability/central-limit-theorems/chen-stein-poisson-approximation/poisson-prob.md)
- [Measurable functions of independent random variables are independent](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/i-indep-fun-comp.md)
- [Second Borel–Cantelli lemma for independent measurable sets](../../../Probability/foundations/independence-and-zero-one-laws/borel-cantelli-lemmas/second-borel-cantelli-lemma/measure-limsup-eq-one.md), applied to the events that every child in a generation gains at least one mutation, not to the clicks themselves.

## Background

The [deterministic infinite-population equilibrium](poisson-equilibrium-of-asexual-mutation-selection-balance.md)
for $0<s<1$ is a comparison, not a premise. Its zero-load frequency $e^{-U/s}$
gives a benchmark class size $Ne^{-U/s}$, not a stationary law for the finite
population or a formula for the click rate.

## Sources

- J. Audiffren and E. Pardoux, [*Muller's ratchet clicks in finite time*](https://arxiv.org/abs/1303.2037v1), *Stochastic Processes and their Applications* 123 (2013), 2370–2397. In arXiv:1303.2037v1, §1, p. 2 **before** (1.1), the authors give the discrete model and its almost-sure finite-time clicking argument: in every generation all offspring gain mutations with probability $(1-e^{-U})^N$, forcing a click. Here $U=\lambda$ and $s=\alpha$ with the endpoint $1$ excluded. The abstract explains finite-time clicking in terms of divergence of the minimum, and §1, p. 3 discusses successive clicks. The numbered theorems concern the diffusion, not the discrete result.
- J. Felsenstein, [*Theoretical Evolutionary Genetics*](https://felsenst.github.io/pgbook/pgbook.pdf), University of Washington, December 2019, §VIII.8, p. 397: irreversibility of the minimum load and repeated losses of the least-loaded class.
- A. Etheridge, P. Pfaffelhuber and A. Wakolbinger, [*How often does the ratchet click? Facts, heuristics, asymptotics*](https://arxiv.org/abs/0709.2775v1), in *Trends in Stochastic Analysis* (2009), 365–390, §1, p. 2 and §2, p. 5 of arXiv:0709.2775v1: the discrete sampling rule and the large-population comparison for $0<s<1$.
