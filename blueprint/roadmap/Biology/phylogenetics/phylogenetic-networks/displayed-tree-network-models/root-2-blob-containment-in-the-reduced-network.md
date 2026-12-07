# Root 2-blob containment in the reduced network

This page concerns the displayed tree model on a network whose root lies in a 2-blob with all the blob's variables hidden. It asks how the distributions of that network relate to those of a reduced network, in which the blob is replaced by a hidden root with two edges.

**Displayed tree model.** Let $G = (V,D)$ be a DAG (root: indegree 0; leaves: outdegree 0; tree vertices: indegree 1; reticulations: indegree $> 1$), with a random variable $X_v$ on a common state space $\Sigma$ at each vertex, internal ones hidden. The root variable has a distribution $\pi$ from a set $RD$ of root distributions on $\Sigma$. Each edge $u \to v$ carries a transition matrix $M^{uv}$ from a family $TM$, and for a matrix $M$ we write $M(x_v \mid x_u)$ for the probability of state $x_v$ at $v$ given state $x_u$ at $u$. A reticulation $v$ selects one parent $u$ with reticulation probability $\gamma_{uv}$ and inherits along that edge, so $p(x_v \mid x_{\mathrm{pa}(v)}) = \sum_{u} \gamma_{uv} M^{uv}(x_v \mid x_u)$, where the sum runs over the set $\mathrm{pa}(v)$ of parents of $v$. The model is the DAG graphical model with these structured conditionals, marginalized to the leaves.

**Closure conditions on $TM$.** $TM$ is multiplicatively closed if $M^1M^2 \in TM$ for all $M^1, M^2 \in TM$. Let $MD = \{(M(x_b \mid x_a)\pi(x_a))_{x_a, x_b \in \Sigma} : M \in TM, \pi \in RD\}$ be the set of two-variable marginal distributions. $TM$ is closed under marginal convex combinations if $\delta P^1 + (1-\delta)P^2 \in MD$ for all $P^1, P^2 \in MD$ and $\delta \in [0,1]$.

**Root 2-blob.** A 2-blob is a biconnected piece of the underlying undirected graph of $G$. Let $B$ be the vertex set of a 2-blob, with every $X_b$, $b \in B$, hidden. It is a root 2-blob if it contains the root. Then it has two sinks $b_1, b_2$, with edges $b_1 \to c_1$, $b_2 \to c_2$ out of it. The graph $G'$ deletes $B \setminus \{b_1,b_2\}$ (those vertices and their incident edges) and adds a hidden root $a$ with edges $a \to b_1$, $a \to b_2$.

**Theorem.** Let $G$ have a root 2-blob $B$ with sinks $b_1, b_2$, with every $X_b$, $b \in B$, hidden, and let $G'$ be as above. If $TM$ is multiplicatively closed, closed under marginal convex combinations, and root unidentifiable with the root distributions $RD$ (for every $M^1 \in TM$, $\pi^1 \in RD$ there are $M^2 \in TM$, $\pi^2 \in RD$ with $M^1(x_b \mid x_a)\pi^1(x_a) = M^2(x_a \mid x_b)\pi^2(x_b)$ for all $x_a, x_b$), then every distribution from $G$ is a distribution from $G'$.

## Sources

- S. Sullivant, "Phylogenetic network models as graphical models", *Bulletin of Mathematical Biology* 88(8) (2026), 136, Proposition 5.6, <https://doi.org/10.1007/s11538-026-01695-3> (preprint arXiv:2507.23056).
