# Likelihood of allele counts on an absorbing frequency grid

Consider the one-step process used to approximate a selected allele's frequency without recurrent
mutation. Its states are grid points $0=z_0<z_1<\cdots<z_{H-1}=1$, where $H\ge 3$ is an integer.
At the time $\tau_0$ when the allele arises, the process starts at the grid point
$z_{j_0}=1/(2N_e)$, where $N_e$ is the effective diploid population size and $0<j_0<H-1$.
Times are in units of $2N_e$ generations.

The grid index $J_\tau$ is a continuous-time Markov chain. Its rate matrix $Q$ has zero first and
last rows. For each $1\le i\le H-2$ the rates to the right and left are $\beta_i,\delta_i\ge 0$:

$$
Q_{i,i+1}=\beta_i,\qquad Q_{i,i-1}=\delta_i,\qquad Q_{ii}=-(\beta_i+\delta_i).
$$

All remaining entries are zero. Sample at $m\ge 1$ times $\tau_1,\ldots,\tau_m$ after the allele
arises, with $\tau_0<\tau_1<\cdots<\tau_m$. Set $P_k=\exp((\tau_k-\tau_{k-1})Q)$ for $1\le k\le m$.
Given the indices at these times, the counts $Y_k$ of the derived allele in samples of
$n_k$ chromosomes are independent with laws $\mathrm{Bin}(n_k,z_{J_{\tau_k}})$.
For positive integer sizes $n_k$ and observed integers $0\le y_k\le n_k$ put

$$
b_k(j)=\binom{n_k}{y_k}z_j^{y_k}(1-z_j)^{n_k-y_k},\qquad 0^0=1.
$$

**Unconditional likelihood.** Start the forward vector at $v_0(i)=\mathbf 1_{\{i=j_0\}}$ and set

$$
v_k(j)=b_k(j)\sum_{i=0}^{H-1}v_{k-1}(i)P_k(i,j),\qquad 0\le j<H,\quad 1\le k\le m.
$$

Then the probability of the observed counts under this chain is

$$
\Pr(Y_1=y_1,\ldots,Y_m=y_m)=\sum_{j=0}^{H-1}v_m(j).
$$

The sum includes both absorbing states. There is no conditioning on the allele still segregating
at the final sample. This is a likelihood for the specified grid chain, not an error bound for
the diffusion approximation.

## Depends on

- [Rate matrix](../../../Probability/markov-chains/finite-continuous-time-markov-chains/rate-matrices-of-finite-continuous-time-markov-c/is-rate-matrix.md)
- [Transition semigroup of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/the-transition-semigroup-of-a-finite-continuous/ctmc-transition.md)
- [Path of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-path.md)
- [Binomial law as a probability measure](../../../Probability/central-limit-theorems/poisson-limit-theorem/binomial-prob-measure.md)
- [Regular conditional distribution (kernel form)](../../../Probability/foundations/conditional-expectation-and-conditioning/regular-conditional-distributions/is-regular-conditional-distribution.md)
- [Forward vector of a time-inhomogeneous chain](../../../Probability/markov-chains/chapman-kolmogorov-equations/forward-vec.md)

## Proof depends on

- [Finite-dimensional distributions of a continuous-time Markov chain](../../../Probability/markov-chains/finite-continuous-time-markov-chains/finite-continuous-time-markov-chains-as-path-pro/ctmc-input-measure-real-ctmc-path-fdd.md)
- [Integration against a conditional distribution](../../../Probability/foundations/conditional-expectation-and-conditioning/conditional-expectation/integral-comp-eq-integral-cond-distrib.md)
- [Path sums are computed by the forward vector](../../../Probability/markov-chains/chapman-kolmogorov-equations/sum-path-weight-mul.md)

## Sources

- A.-S. Malaspinas, O. Malaspinas, S. N. Evans and M. Slatkin, [Estimating Allele Age and Selection Coefficient from Time-Serial Data](https://pmc.ncbi.nlm.nih.gov/articles/PMC3454883/), *Genetics* 192 (2012), 599–607, Materials and Methods, Theory, Eqs. (1)–(4) for the likelihood factorization, (6)–(7) for the grid chain and (8) with its surrounding text for the unconditional likelihood. The forward vector writes the path sum with one index per sampling time.
