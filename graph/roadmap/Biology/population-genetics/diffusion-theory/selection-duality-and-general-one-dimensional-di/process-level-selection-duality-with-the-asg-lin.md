# Selection duality for every solution of the Wright–Fisher martingale problem

Let $\sigma\ge0$ and $x\in[0,1]$. Under a probability measure $\mu$, let $X$ be any [solution of the Wright–Fisher martingale problem](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md) with selection coefficient $\sigma$, no mutation and $X_0=x$ almost surely. Start the [non-explosive ancestral selection graph line count](realized-asg-line-counting-process-countable-ctm.md) $N$ at $n\in\mathbb N_0$, with the same $\sigma$. Each line branches at rate $\sigma$ and each unordered pair coalesces at rate one.

For every $t\ge0$,

$$\mathbb E_\mu[(1-X_t)^n]=\mathbb E_n[(1-x)^{N_t}].$$

Here $\mathbb E_n$ denotes expectation for the chain started at $n$. The two processes may live on different probability spaces. For $n=0$ both sides are one: state zero is absorbing and $0^0=1$. No Markov property or uniqueness assumption for $X$ is needed.

## Depends on

- [Martingale problem for the Wright–Fisher diffusion](../fixation-and-absorption-in-the-wright-fisher-dif/is-wright-fisher-solution.md)
- [The ancestral selection graph line count as a non-explosive chain](realized-asg-line-counting-process-countable-ctm.md)

## Proof depends on

- [Martingale problem with selection and two-way mutation](../wright-fisher-diffusion-with-mutation/two-way-mutation-and-selection-wright-fisher-mar.md)
- [Without mutation the generator is the selection generator](../wright-fisher-diffusion-with-selection-and-mutat/selection-mutation-generator-zero-zero.md)
- [Duality of the Wright–Fisher diffusion with the killed ancestral selection graph](killed-asg-duality-with-the-wright-fisher-diff.md)
- [Line counts of the killed and ordinary ancestral selection graphs without mutation](killed-asg-line-count-without-mutation.md)

## Related

- [Selection duality in operator form](generator-one-sub-pow-eq-asg-generator.md)
- [Fixation probability from the ancestral selection graph](fixation-probability-from-the-asg.md)

## Sources

- I. Kaj and C. F. Mugal, [*The non-equilibrium allele frequency spectrum in a Poisson random field framework*](https://arxiv.org/abs/1512.04925v1), Theoretical Population Biology 111 (2016). In arXiv:1512.04925v1, p. 6 gives the diffusion coefficients and §3.2, pp. 16–17, (13), (17) and the duality display following (17) give the chain and the moment identity for $\gamma=\sigma\ge0$.
- E. Baake and A. Wakolbinger, [*Lines of descent under selection*](https://arxiv.org/abs/1710.08209v1), Journal of Statistical Physics 172 (2018). In arXiv:1710.08209v1, §4, pp. 10–11, (6), Proposition 1, (7), the discussion of $\vartheta=0$ and the generators following (9) give the no-mutation case, including $n=0$ and the endpoints of the frequency interval.
- M. Fischer, [*Markov processes and martingale problems*](https://www.math.unipd.it/~fischer/Didattica/MarkovMP.pdf), University of Padua notes, 4 May 2012, Definition 3.1 (p. 6), (4.4)–(4.5) and Theorem 4.2 with its proof sketch (pp. 17–18), for the correspondence between continuous martingale-problem solutions and weak solutions of the stochastic equation.
- M. Birkner, [*Stochastic population models*](https://www.staff.uni-mainz.de/birkner/SPM2526/StochPopModels_25-26.pdf), Mainz course notes, 19 February 2026, Fact 3.4.4 and §3.4.1, Observation 3.4.6, pp. 108–110, for the normalization of the selection terms in the generator and the line-count rates: Birkner's selection parameter is $2\sigma$.
