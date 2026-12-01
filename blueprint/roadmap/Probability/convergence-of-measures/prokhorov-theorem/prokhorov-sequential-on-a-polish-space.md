# Prokhorov's theorem, sequential form on a Polish space

Let $X$ be a complete separable metric space with its Borel σ-field, and give the probability measures on $X$ the topology of weak convergence. A set $A$ of probability measures on $X$ is tight, that is, for every $\varepsilon > 0$ there is a compact $K_\varepsilon \subseteq X$ with $\mu(K_\varepsilon) \ge 1 - \varepsilon$ for every $\mu \in A$, if and only if every sequence in $A$ has a subsequence that converges weakly to a probability measure on $X$.

This extends the card's main statement from the real line to every complete separable metric space.

**Proof.** The space of probability measures on $X$ is pseudometrizable, because the Lévy–Prokhorov pseudometric metrizes weak convergence, so a subset of it is compact exactly when it is sequentially compact. If $A$ is tight, its closure is compact by Prokhorov's theorem, hence sequentially compact, and a sequence in $A$ is a sequence in the closure. Conversely, suppose every sequence in $A$ has a weakly convergent subsequence and let $(\nu_n)$ be a sequence in the closure of $A$. With $d$ the Lévy–Prokhorov pseudometric, choose $\mu_n \in A$ with $d(\mu_n, \nu_n) < 1/n$; a subsequence $\mu_{n_k}$ converges to some $\mu$, and then $\nu_{n_k} \to \mu$ as well, with $\mu$ in the closure of $A$. So the closure of $A$ is sequentially compact, hence compact. Finally, $X$ is second countable, as the balls of rational radius about the points of a countable dense set form a countable base, so a set of probability measures with compact closure on the complete, second-countable space $X$ is tight.

## Depends on

None: the statement defines tightness and weak convergence in place.

## Proof depends on

- [Prokhorov's theorem: tight sets of probability measures are relatively compact](../prokhorov-theorem-on-a-polish-space.md)
- [The Lévy–Prokhorov metric metrizes convergence in distribution](levy-prokhorov-metric-metrizes-convergence-in-distribution.md)
- [In a pseudometrizable space, compact sets are exactly the sequentially compact sets](../../../Topology/topological-spaces/compact-iff-sequentially-compact.md)
- [Relatively compact sets of probability measures are tight](tight-of-relatively-compact.md)

## Sources

- S. R. S. Varadhan, *Weak convergence and compactness*, Chapter 4 of lecture notes on probability, New York University, 2011, Theorem 4.3 and Remark 4.1, <https://math.nyu.edu/~varadhan/Spring11/topics4.pdf>.
