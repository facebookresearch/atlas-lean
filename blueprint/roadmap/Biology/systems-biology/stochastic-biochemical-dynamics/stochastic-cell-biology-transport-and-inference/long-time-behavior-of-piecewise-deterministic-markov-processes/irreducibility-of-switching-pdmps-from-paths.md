# Irreducibility of switching PDMPs from paths

This page concerns piecewise deterministic Markov processes that follow one of several flows and switch between them at random times. It asks how to check the irreducibility condition (a) of the stability-or-sweeping theorem from the paths that the process can actually follow.

**Switching flows.** Let $G$ be an open subset of $\mathbb R^d$ and $I = \{1,\dots,k\}$. For each $i \in I$ let $g_i\colon G \to \mathbb R^d$ be a $C^1$ vector field whose flow $\pi^i_t$ (the solution of $x' = g_i(x)$ at time $t$) exists in $G$ for all $t \ge 0$, and for $i \ne j$ let $q_{ji}\colon G \to [0,\infty)$ be bounded and continuous. Consider the PDMP on $G \times I$ that follows $x' = g_i(x)$ in state $i$ and switches $i \to j$ at rate $q_{ji}(x)$. Let $\{P(t)\}_{t\ge0}$ be the stochastic semigroup of the densities of the process on $L^1(G\times I)$, with the product of Lebesgue measure $dx$ and counting measure $di$. A **stochastic attractor** is a measurable set $S \subset G$ with $\lim_{t\to\infty}\int_{S\times I}P(t)f(x,i)\,dx\,di = 1$ for every density $f$. Assume that the process started in $S \times I$ stays in $S \times I$, and restrict the semigroup to $L^1(E,\mathcal B(E),m)$, where $E = S \times I$ and $m = dx\times di$.

Two states $(x,i), (y,j) \in E$ are **joined by a concatenation of flow pieces** (a path of the process $(x(t),i(t))$) if there are $n\in\mathbb N$, $(i_1,\dots,i_n)\in I^n$ and $(t_1,\dots,t_n)\in(0,\infty)^n$ with $i_1 = i$, $i_n = j$ and $y = \pi^{i_n}_{t_n}\circ\cdots\circ\pi^{i_1}_{t_1}(x)$, such that every switch along it can be made by the process: for each $l < n$ with $i_{l+1} \ne i_l$, the rate $q_{i_{l+1}i_l}(z_l) > 0$ at the switching point $z_l = \pi^{i_l}_{t_l}\circ\cdots\circ\pi^{i_1}_{t_1}(x)$. **Condition (a)** of [Stability or sweeping from compact sets](stability-or-sweeping-from-compact-sets.md) for the restricted semigroup is that $\int_0^\infty P(t)f\,dt > 0$ $m$-almost everywhere for every density $f$ on $E$.

**Lemma.** Condition (a) holds if almost every two states can be joined by a concatenation of flow pieces, that is, if $m\times m$-almost every pair of states of $E$ is joined in this way.

## Sources

- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise Deterministic Markov Processes in Biological Models", in Springer Proceedings in Mathematics & Statistics (2015), 235–255, <https://doi.org/10.1007/978-3-319-12145-1_15>. Published version of arXiv:1512.02093, cited next; locators there refer to the arXiv version.
- Ryszard Rudnicki, Marta Tyran-Kamińska, "Piecewise deterministic Markov processes in biological models", arXiv (2015). Section 4 "Long time behavior", paragraph after Theorem 2 on checking condition (a). <https://doi.org/10.48550/arXiv.1512.02093>
