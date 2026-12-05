# Sample frequency spectrum in terms of the moments of the frequency spectrum

Let $f(\cdot, t)$ be the [frequency spectrum](forward-equation-for-the-frequency-spectrum.md) at a time $t > 0$, let $g(x, t) = x(1 - x) f(x, t)$, and suppose that $\int_0^1 g(x, t)\, dx$ is finite, so that every moment $\mu_m(t) = \int_0^1 x^m g(x, t)\, dx$, $m \ge 0$, is finite. For a sample of $n \ge 2$ chromosomes, drawn with replacement and independently at each locus, the expected number of loci at which exactly $i$ of the $n$ sampled chromosomes carry the derived allele is

$$f_i(t) = \binom{n}{i} \int_0^1 x^i (1 - x)^{n - i} f(x, t)\, dx, \qquad 0 < i \le n.$$

For every $i$ with $1 \le i \le n - 1$,

$$f_i(t) = \binom{n}{i} \sum_{j=0}^{n - i - 1} (-1)^j \binom{n - i - 1}{j}\, \mu_{j + i - 1}(t).$$

## Depends on

- [Forward equation and influx boundary condition for the allele frequency spectrum](forward-equation-for-the-frequency-spectrum.md)

## Proof sketch

For $1 \le i \le n - 1$, $x^i (1 - x)^{n - i} f(x, t) = x^{i - 1}(1 - x)^{n - i - 1} g(x, t)$; expanding $(1 - x)^{n - i - 1}$ by the binomial theorem and integrating term by term gives the formula (Section 7, (50) and (51)).

## Remarks

The source takes the sampling formula from Griffiths (2003), as it cites it; it is the one-population case of the [expected joint allele-frequency spectrum](../expected-joint-allele-frequency-spectrum-and-poisson-likelihood.md), with $f(\cdot, t)$ as the density. It writes the moment formula without a range of $i$; for $i = n$ the factor $(1 - x)^{n - i - 1}$ is not a polynomial and the formula does not apply. At equilibrium the same sampling formula applied to the stationary density is the [expected site frequency spectrum under the Poisson random field](../expected-sfs.md). For the Wright–Fisher diffusion with changing population size the moments solve the [moment equations](moment-equations-for-the-frequency-spectrum.md).

## Sources

- S. N. Evans, Y. Shvets and M. Slatkin, Non-equilibrium theory of the allele frequency spectrum, *Theor. Popul. Biol.* 71 (2007), 109–119, <https://doi.org/10.1016/j.tpb.2006.06.005>, Section 7, (50) and (51). Section and equation numbers as in arXiv:q-bio/0604010v2, <https://arxiv.org/abs/q-bio/0604010v2>.
