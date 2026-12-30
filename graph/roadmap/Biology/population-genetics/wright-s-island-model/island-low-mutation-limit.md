# Low-mutation identity ratio in the finite island model

Consider $d\ge 2$ demes with $2N$ gene copies each, $N\ge 1$, with neutral
[Wright–Fisher sampling](../wright-fisher-markov-chain/wright-fisher.md). Backwards by one generation,
a lineage in $i$ chooses its parental deme $k$ with probability $r_{ii}=1-m$ or
$r_{ik}=m/(d-1)$ for $k\ne i$, where $0<m<1$. Distinct lineages choose independently; in the
chosen deme the parental copy is uniform. Two lineages merge when they choose the same copy.

Track the ordered pair of demes in a finite Markov chain, with a single absorbing state for coalescence.
For two distinct copies sampled in demes $i,j$, the mean number $T_{ij}$ of generations to coalescence
is finite and satisfies

$$
T_{ij}=1+\sum_{k,\ell=1}^d r_{ik}r_{j\ell}
\left(1-\frac{\mathbf 1_{\{k=\ell\}}}{2N}\right)T_{k\ell}.
$$

For a **within-deme pair**, choose one deme uniformly for both samples. For a **total-population pair**,
choose the two demes independently and uniformly, allowing them to coincide. In both cases sample
uniformly from the indicated demes, without replacement if they coincide. Write $T_0,\bar T$ for the
respective mean times.

Conditional on the genealogy, the mutation indicators for all transmissions on both branches are
mutually independent, with mutation probability $0<v<1$ per transmission. For either sampling rule,
let $p(t)$ be the probability that the pair coalesces exactly $t$ generations back. The probability
of identity, meaning no mutation on either branch since the common ancestor, is

$$
F(v)=\sum_{t=1}^{\infty}p(t)(1-v)^{2t}.
$$

Denote the within-deme and total-population probabilities by $F_0(v)$ and $\bar F(v)$, respectively. Then

$$
\lim_{v\downarrow 0}\frac{F_0(v)-\bar F(v)}{1-\bar F(v)}=1-\frac{T_0}{\bar T}.
$$

## Depends on

- [Neutral Wright–Fisher transition matrix](../wright-fisher-markov-chain/wright-fisher.md)
- [Finite-state Markov chain with a given transition matrix](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/is-finite-markov-chain.md)
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md)

## Proof depends on

- [Geometric tail and finite mean of the absorption time](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/geometric-tail-of-the-absorption-time.md)
- [Poisson equation for the mean absorption time](../../../Probability/markov-chains/stationary-laws-reversibility-and-absorption-in-finite-chains/finite-markov-chains/poisson-equation-for-the-mean-absorption-time.md)
- [All of the first $k$ trials fail](../../../Probability/distributions/discrete/bernoulli-binomial-and-hypergeometric-laws/independent-bernoulli-trials-with-both-outcomes/measure-real-forall-lt-eq-pow.md)
- [Dominated convergence theorem along a countably generated filter](../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md)

## Sources

- R. A. Blythe and A. J. McKane, *Stochastic Models of Evolution in Genetics, Ecology and Linguistics*,
  J. Stat. Mech.: Theory Exp. (2007), [arXiv:cond-mat/0703478v1](https://arxiv.org/abs/cond-mat/0703478v1),
  §4.1, p. 31 (neutral mutations on a given genealogy); §5, pp. 34–35 (backward probabilities and
  symmetric islands); §5.1, p. 36, (106), p. 38, the mutation model and (113), and p. 39, (114)–(115)
  and the paragraph after (115). Here $v$ denotes the per-generation mutation probability in (113),
  and deme size is $2N$ gene copies.
- R. Durrett, *Probability Models for DNA Sequence Evolution*, 2nd ed., Springer (2008),
  [author's final TeX version](https://sites.math.duke.edu/~rtd/Gbook/PM4DNA_0317.pdf), §4.5, p. 148;
  §4.6, pp. 150, 152–153 (distinct copies in §4.6.2 and sampling weights before (4.15)); §4.7,
  p. 157, (4.21), the no-mutation formula immediately below it and the approximation (4.22).
