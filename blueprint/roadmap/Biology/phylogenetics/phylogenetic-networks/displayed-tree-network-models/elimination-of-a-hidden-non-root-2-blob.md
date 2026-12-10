# Elimination of a hidden non-root 2-blob

This page concerns the displayed tree model on a network that contains a 2-blob away from the root, with all the blob's variables hidden. It asks whether replacing the whole blob by a single edge changes the family of distributions on the observed variables.

**Displayed tree model.** Let $G = (V,D)$ be a DAG (root: indegree 0; leaves: outdegree 0; tree vertices: indegree 1; reticulations: indegree $> 1$), with a random variable $X_v$ on a common state space $\Sigma$ at each vertex, internal ones hidden. Each edge $u \to v$ carries a transition matrix $M^{uv}$ from a family $TM$, whose entry $M^{uv}_{x_u x_v}$ is the probability of state $x_v$ at $v$ given state $x_u$ at $u$. A reticulation $v$ selects one parent $u$ with reticulation probability $\gamma_{uv}$ and inherits along that edge, so $p(x_v \mid x_{\mathrm{pa}(v)}) = \sum_{u} \gamma_{uv} M^{uv}_{x_u x_v}$, where the sum runs over the set $\mathrm{pa}(v)$ of parents of $v$. The model is the DAG graphical model with these structured conditionals, marginalized to the leaves.

**Closure conditions on $TM$.** $TM$ is multiplicatively closed if $M^1M^2 \in TM$ for all $M^1, M^2 \in TM$. It is closed under convex combinations if $\delta M^1 + (1-\delta)M^2 \in TM$ for all $M^1, M^2 \in TM$ and $\delta \in [0,1]$. It is *splittable* if for any $M^1,\dots,M^k \in TM$ there is $N \in TM$ with $M^iN^{-1} \in TM$ for all $i$, where $N^{-1}$ is the inverse matrix of $N$.

**Non-root 2-blob.** A 2-blob is a biconnected piece of the underlying undirected graph of $G$. Let $B$ be the vertex set of a 2-blob, with every $X_b$, $b \in B$, hidden. The 2-blob is a non-root 2-blob if it does not contain the root. Then it has a source $b_1$ and a sink $b_2$, and it is entered by the edge $a \to b_1$ and left by the edge $b_2 \to c$. Deleting $B$ means removing its vertices and all edges incident to them.

**Theorem.** Let $G$ have a non-root 2-blob with vertex set $B$, entered by $a \to b_1$ and left by $b_2 \to c$, with every $X_b$, $b \in B$, hidden. If $TM$ is multiplicatively closed, closed under convex combinations and splittable, deleting $B$ and adding the edge $a \to c$ gives the same family of distributions as $G$.

## Sources

- S. Sullivant, "Phylogenetic network models as graphical models", *Bulletin of Mathematical Biology* 88(8) (2026), 136, Proposition 5.4, <https://doi.org/10.1007/s11538-026-01695-3> (preprint arXiv:2507.23056).
