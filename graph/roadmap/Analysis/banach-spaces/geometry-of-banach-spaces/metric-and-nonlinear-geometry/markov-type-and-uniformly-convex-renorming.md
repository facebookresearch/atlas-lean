# Nontrivial Markov type and uniformly convex renorming, as a statement

Let $X$ be a real Banach space, possibly the zero space. For a finite state set $S$, let $\pi$ be a probability vector and $P$ a nonnegative row-stochastic matrix satisfying $\pi_iP_{ij}=\pi_jP_{ji}$. The path $(s_0,\ldots,s_n)$ has weight $\pi_{s_0}\prod_{i<n}P_{s_i s_{i+1}}$. Say $X$ has nontrivial Markov type if there are real $p>1$ and $K>0$ such that for all these chains, all maps $f:S\to X$ and all integers $n\ge1$,

$$\mathbb E\|f(s_n)-f(s_0)\|^p\le K^p n\,\mathbb E\|f(s_1)-f(s_0)\|^p.$$

This is the statement that this holds if and only if $X$ admits a real seminorm $N$ with $a\|x\|\le N(x)\le b\|x\|$ for $a,b>0$, which is uniformly convex: for every $0<\epsilon\le2$ some $\delta>0$ satisfies $N((x+y)/2)\le1-\delta$ whenever $N(x),N(y)\le1$ and $N(x-y)\ge\epsilon$.

Naor (2012) writes that "the following question remains open. Question 4. Does there exist a Banach space $(X, \|\cdot\|_X)$ with Markov type $p > 1$ yet $(X, \|\cdot\|_X)$ does not admit a uniformly smooth norm?" A proof has been claimed in an OpenAI preprint, "Nontrivial Markov Type Forces Superreflexivity" (23 September 2026), whose abstract states: "This answers Naor’s question: every real Banach space with nontrivial Markov type admits an equivalent uniformly smooth norm."

## Depends on

- [Markov type of a metric space](markov-type-of-a-metric-space.md)

## Proof depends on

- [Pisier’s power-type smooth renorming theorem](pisier-power-type-smooth-renorming.md)
- [An equivalent power-type smooth norm implies Markov type](power-type-smooth-renorming-implies-markov-type.md)

## Expansion


The Markov type definition and the steps from uniformly smooth renorming to nontrivial Markov type are covered. Add a standalone definition of uniformly convex renorming, the link between uniformly convex and uniformly smooth renorming, and the intermediate results in the preprint’s argument from nontrivial Markov type to renormability.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the statement `OAI.MarkovSuperreflexivity.hasNontrivialMarkovType_iff_hasEquivalentUCNorm` in the challenge file [lean/ComparatorChallenges/MarkovType.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MarkovType.lean#L71-L73), with the [Comparator configuration](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/ComparatorChallenges/MarkovType.json), which permits only the axioms propext, Quot.sound and Classical.choice.
- A. Naor, *An introduction to the Ribe program*, Jpn. J. Math. 7 (2012), 167–233, <https://doi.org/10.1007/s11537-012-1222-7>: Question 4; read in [arXiv:1205.5993](https://arxiv.org/abs/1205.5993).
- OpenAI, *Nontrivial Markov Type Forces Superreflexivity* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nontrivial-Markov-Type-Forces-Superreflexivity-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
