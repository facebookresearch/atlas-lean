# An exponential total-variation bound for the graph switch chain, as a statement

For $n\ge4$ and a graphical degree function $d:[n]\to\{0,\ldots,n-1\}$ with $N>1$ labelled simple undirected realizations, use the lazy switch chain and its uniform law $u$ defined in the [lazy switch-chain model](degree-sequence-switch-kernel.md). The total-variation distance is half the sum of absolute differences in mass. This is the statement that, for every $t\in\mathbb N$ and starting realization $G$,

$$
\|P^t(G,\cdot)-u\|_{\rm TV}\le\frac{\sqrt N}{2}\exp\!\left(-\frac{t}{24n^2\binom n4}\right).
$$

Erdős, Greenhill, Mezei, Miklós, Soltész and Soukup (2022) state the Kannan–Tetali–Vempala conjecture, "The switch Markov chain is rapidly mixing for any bipartite, directed, or unconstrained degree sequence." (their Conjecture 1.1), and prove rapid mixing on every $P$-stable family of degree sequences, "a common generalization of every known result that shows the rapid mixing nature of the switch Markov chain on a region of degree sequences" (Eur. J. Combin. 99 (2022), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Polynomial mixing of the switch chain for every graphical degree sequence" (OpenAI Math Release preprint OAI:Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026, September 25, 2026, Theorem 1.1 and its proof). The source is a preprint; no published version is listed.

## Depends on

- [The lazy switch chain on labelled degree realizations](degree-sequence-switch-kernel.md)

## Proof depends on

- [Spectral gap and mixing time for the lazy graph switch chain, as a statement](switch-chain-gap-and-mixing.md)

## Sources

- [Comparator statement: `OAI.Problem315.switch_chain_tv_bound`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.lean#L159-L161), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/131.md)
- P. L. Erdős, C. Greenhill, T. R. Mezei, I. Miklós, D. Soltész and L. Soukup, "The mixing time of switch Markov chains: a unified approach", *European Journal of Combinatorics* 99 (2022), 103421, <https://doi.org/10.1016/j.ejc.2021.103421>: abstract and Conjecture 1.1; read in [arXiv:1903.06600v5](https://arxiv.org/abs/1903.06600v5).
- OpenAI, "Polynomial mixing of the switch chain for every graphical degree sequence", OpenAI Math Release preprint OAI:Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026, September 25, 2026, Theorem 1.1 and its proof, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026/main.pdf>. The source is a preprint; no published version is listed.
- [Background: Cooper, Dyer and Greenhill, *Sampling regular graphs and a peer-to-peer network*, Combinatorics, Probability and Computing 16 (2007), 557–593](https://doi.org/10.1017/S0963548306007978)
