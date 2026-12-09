# Spectral gap and mixing time for the lazy graph switch chain, as a statement

Let $n\ge4$ and let $d:[n]\to\{0,\ldots,n-1\}$ be graphical. Write $N=|\mathcal G_d|$. On the labelled realizations, stay put with probability $1/2$; otherwise choose uniformly a four-set and one of the six ordered pairs of distinct perfect matchings on it. Replace the first matching by the second if valid, and stay put if not. Let $P$ be this transition matrix and $u$ the uniform law on the $N$ states. Set $t_{\rm mix}=\min\{t\in\mathbb N:\ \|P^t(G,\cdot)-u\|_{\rm TV}\le1/4\text{ for all }G\}$.

This is the statement that the time exists and is at most $2n^8$. If $N=1$, mixing already holds at $t=0$ and the minimum is zero. If $N>1$, for every real test function $f$ on the state space,

$$
\frac{\operatorname{Var}_u(f)}{24n^2\binom n4}\;\le\;\langle f,(I-P)f\rangle_u,
$$

where the inner product is the uniform average of the product.

Erdős, Greenhill, Mezei, Miklós, Soltész and Soukup (2022) state the Kannan–Tetali–Vempala conjecture, "The switch Markov chain is rapidly mixing for any bipartite, directed, or unconstrained degree sequence." (their Conjecture 1.1), and prove rapid mixing on every $P$-stable family of degree sequences, "a common generalization of every known result that shows the rapid mixing nature of the switch Markov chain on a region of degree sequences" (Eur. J. Combin. 99 (2022), abstract). As of 9 December 2026, a proof of the statement here has been claimed in an OpenAI preprint, "Polynomial mixing of the switch chain for every graphical degree sequence" (OpenAI Math Release preprint OAI:Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026, September 25, 2026, Theorem 1.1). The source is a preprint; no published version is listed.

**Conventions.** The transition places mass $1/(12\binom n4)$ on each ordered proposal, including failed proposals in the diagonal mass. Total variation is half the sum of absolute atom differences.

## Depends on

- [The lazy switch chain on labelled degree realizations](degree-sequence-switch-kernel.md)

## Sources

- [Comparator statement: `OAI.Problem315.switch_chain_main`](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.lean#L155-L157), in the formal development in the openai/math repository at commit 3344da59, with its [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/SwitchChain.json).
- [Formalization scope](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/docs/131.md)
- P. L. Erdős, C. Greenhill, T. R. Mezei, I. Miklós, D. Soltész and L. Soukup, "The mixing time of switch Markov chains: a unified approach", *European Journal of Combinatorics* 99 (2022), 103421, <https://doi.org/10.1016/j.ejc.2021.103421>: abstract and Conjecture 1.1; read in [arXiv:1903.06600v5](https://arxiv.org/abs/1903.06600v5).
- OpenAI, "Polynomial mixing of the switch chain for every graphical degree sequence", OpenAI Math Release preprint OAI:Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026, September 25, 2026, Theorem 1.1, <https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Polynomial-Mixing-of-the-Switch-Chain-for-Every-Graphical-Degree-Sequence-September-25-2026/main.pdf>. The source is a preprint; no published version is listed.
- [Background: Cooper, Dyer and Greenhill, *Sampling regular graphs and a peer-to-peer network*, Combinatorics, Probability and Computing 16 (2007), 557–593](https://doi.org/10.1017/S0963548306007978)
