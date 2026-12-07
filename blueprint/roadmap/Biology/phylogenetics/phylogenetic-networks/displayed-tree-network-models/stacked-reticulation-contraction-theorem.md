# Stacked reticulation contraction theorem

This page concerns the displayed tree model on a phylogenetic network. It asks whether contracting an edge out of a hidden vertex of outdegree 1, as in a stacked pair of reticulations joined by an edge, changes the family of distributions on the leaves.

**Displayed tree model.** Let $G = (V,D)$ be a DAG (root: indegree 0; leaves: outdegree 0; tree vertices: indegree 1; reticulations: indegree $> 1$), with a random variable $X_v$ on a common state space $\Sigma$ at each vertex, internal ones hidden. Each edge $u \to v$ carries a transition matrix $M^{uv}$ from a family $TM$, whose entry $M^{uv}_{x_u x_v}$ is the probability of state $x_v$ at $v$ given state $x_u$ at $u$. A reticulation $v$ selects one parent $u$ with reticulation probability $\gamma_{uv}$ and inherits along that edge, so $p(x_v \mid x_{\mathrm{pa}(v)}) = \sum_{u} \gamma_{uv} M^{uv}_{x_u x_v}$, where the sum runs over the set $\mathrm{pa}(v)$ of parents of $v$. The model is the DAG graphical model with these structured conditionals, marginalized to the leaves.

**Closure conditions on $TM$.** $TM$ is multiplicatively closed if $M^1M^2 \in TM$ for all $M^1, M^2 \in TM$. It is closed under convex combinations if $\delta M^1 + (1-\delta)M^2 \in TM$ for all $M^1, M^2 \in TM$ and $\delta \in [0,1]$. It is *splittable* if for any $M^1,\dots,M^k \in TM$ there is $N \in TM$ with $M^iN^{-1} \in TM$ for all $i$, where $N^{-1}$ is the inverse matrix of $N$.

**Theorem.** Suppose $G$ has an edge $b \to c$ with $b$ of outdegree 1 and $X_b$ hidden, and let $G'$ contract it (each $a \to b$ becomes $a \to c$, keeping the graph simple). If $TM$ is multiplicatively closed, closed under convex combinations and splittable, then the displayed tree models on $G$ and $G'$ have the same distribution family, also when all reticulation probabilities are required positive.

## Expansion

Locally, a stacked pair of reticulations composes two mixtures of transition matrices; closure under products and convex combinations says this is again a mixture of the allowed type, and splittability lets a common factor $N$ be pulled out of several edge matrices, so a two-step path through the hidden vertex can be rewritten as a single edge. So the conditional law of $X_c$ given its ancestors is the same set of kernels in $G$ and $G'$, and the local modification theorem transfers equality to the full joint law.

## Sources

- S. Sullivant, "Phylogenetic network models as graphical models", *Bulletin of Mathematical Biology* 88(8) (2026), 136, Theorem 5.1, <https://doi.org/10.1007/s11538-026-01695-3> (preprint arXiv:2507.23056).
