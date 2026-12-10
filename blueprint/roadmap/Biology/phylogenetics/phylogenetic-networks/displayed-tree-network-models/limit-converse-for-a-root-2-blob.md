# Limit converse for a root 2-blob

This page concerns the displayed tree model on a network whose root lies in a hidden 2-blob, compared with a reduced network in which the blob is replaced by a hidden root with two edges. It asks whether the distributions of the reduced network can be approached by distributions of the original network.

**Displayed tree model.** Let $G = (V,D)$ be a DAG (root: indegree 0; leaves: outdegree 0; tree vertices: indegree 1; reticulations: indegree $> 1$), with a random variable $X_v$ on a common state space $\Sigma$ at each vertex, internal ones hidden. The root variable has a root distribution $\pi$ on $\Sigma$. Each edge $u \to v$ carries a transition matrix $M^{uv}$ from a family $TM$, whose entry $M^{uv}_{x_u x_v}$ is the probability of state $x_v$ at $v$ given state $x_u$ at $u$. A reticulation $v$ selects one parent $u$ with reticulation probability $\gamma_{uv}$ and inherits along that edge, so $p(x_v \mid x_{\mathrm{pa}(v)}) = \sum_{u} \gamma_{uv} M^{uv}_{x_u x_v}$, where the sum runs over the set $\mathrm{pa}(v)$ of parents of $v$. The model is the DAG graphical model with these structured conditionals, marginalized to the leaves.

**Conditions on $TM$.** $TM$ is *splittable* if for any $M^1,\dots,M^k \in TM$ there is $N \in TM$ with $M^iN^{-1} \in TM$ for all $i$, where $N^{-1}$ is the inverse matrix of $N$. $TM$ contains matrices arbitrarily close to the identity if for every $\epsilon > 0$ some matrix in $TM$ is within distance $\epsilon$ of the identity matrix.

**Root 2-blob.** A 2-blob is a biconnected piece of the underlying undirected graph of $G$. Let $B$ be the vertex set of a 2-blob, with every $X_b$, $b \in B$, hidden. It is a root 2-blob if it contains the root. Then it has two sinks $b_1, b_2$, with edges $b_1 \to c_1$, $b_2 \to c_2$ out of it. The graph $G'$ deletes $B \setminus \{b_1,b_2\}$ (those vertices and their incident edges) and adds a hidden root $a$ with edges $a \to b_1$, $a \to b_2$.

**Theorem.** Let $G$ have a root 2-blob $B$ with sinks $b_1, b_2$, with every $X_b$, $b \in B$, hidden, and let $G'$ be as above. If $TM$ is splittable and contains matrices arbitrarily close to the identity, every distribution from $G'$ is a limit of distributions from $G$.

## Sources

- S. Sullivant, "Phylogenetic network models as graphical models", *Bulletin of Mathematical Biology* 88(8) (2026), 136, Proposition 5.7, <https://doi.org/10.1007/s11538-026-01695-3> (preprint arXiv:2507.23056).
