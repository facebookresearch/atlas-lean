# Reflexivity of Banach spaces finitely representable in a space of nontrivial Markov type, as a statement

Let $X$ be a real normed space, not required complete, and $Y$ a complete real normed space; their underlying types can be in different universes. Assume $X$ has nontrivial Markov type: some real $p>1$ and $K>0$ work in the inequality

$$
\mathbb E\|f(Z_n)-f(Z_0)\|^p\le K^p n\,\mathbb E\|f(Z_1)-f(Z_0)\|^p
$$

for every finite chain, every state map $f$ into $X$, and every positive natural time $n$. A chain is specified by a nonnegative probability vector $\pi$ and nonnegative row-stochastic matrix $P$ satisfying detailed balance $\pi_iP_{ij}=\pi_jP_{ji}$, with path probabilities $\pi_{z_0}\prod_{j<n}P_{z_jz_{j+1}}$. Zero-mass states are allowed.

Suppose that for every finite-dimensional real linear subspace $E\subseteq Y$ and every real $\eta>0$, there exists a linear map $T:E\to X$ with $\|z\|\le\|Tz\|\le(1+\eta)\|z\|$ for every $z\in E$. This is the statement that, under these assumptions, the canonical map $Y\to Y^{**}$ onto the continuous bidual is surjective. This is finite representability of $Y$ **in** $X$, not the reverse condition; neither space must be nonzero.

Naor (2012) writes that "the following question remains open. Question 4. Does there exist a Banach space $(X, \|\cdot\|_X)$ with Markov type $p > 1$ yet $(X, \|\cdot\|_X)$ does not admit a uniformly smooth norm?" The statement here has been claimed in an OpenAI preprint, "Nontrivial Markov Type Forces Superreflexivity" (23 September 2026).

## Depends on

- [Nontrivial Markov type and uniformly convex renorming, as a statement](markov-type-and-uniformly-convex-renorming.md)

## Proof depends on

- [Uniformly convex renorming implies superreflexivity](uniformly-convex-renorming-implies-superreflexivity.md)

## Expansion


The renorming criterion gives the reflexivity step once the ambient space is Banach and admits an equivalent uniformly convex norm. Add the definitions and intermediate results used in the preprint's Markov-type argument, and account for the target's allowance of an incomplete ambient space.

## Sources

- Formal development in the openai/math repository at commit 3344da59: the theorem `OAI.MarkovSuperreflexivity.HasNontrivialMarkovType.finitelyRepresentable_reflexive` in [lean/OAI/Analysis/MarkovType/MarkovReflexivity.lean](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/lean/OAI/Analysis/MarkovType/MarkovReflexivity.lean#L22-L24), a module of the repository's formal development outside its Comparator challenges.
- A. Naor, *An introduction to the Ribe program*, Jpn. J. Math. 7 (2012), 167–233, <https://doi.org/10.1007/s11537-012-1222-7>: Question 4; read in [arXiv:1205.5993](https://arxiv.org/abs/1205.5993).
- OpenAI, *Nontrivial Markov Type Forces Superreflexivity* (23 September 2026, released in the openai/math repository), [paper](https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Nontrivial-Markov-Type-Forces-Superreflexivity-September-23-2026/paper.pdf). The source is a preprint; no published version is listed.
