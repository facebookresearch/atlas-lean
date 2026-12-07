# Even subsets determine segregation probabilities

This page concerns the probability that a bi-allelic site segregates, that is, is not constant, over a subset of a finite set of taxa. It answers whether, and by which formula, the values on subsets of even cardinality fix the values on subsets of odd cardinality.

Let $X$ be a finite set of taxa and consider bi-allelic sites with states $0,1$. For $A \subseteq X$ let $p_A$ be the probability that a site has state 1 exactly on $A$ (any probabilities with $\sum_A p_A = 1$), and $\tilde p_A = (p_A + p_{X \setminus A})/2$. A site **segregates** over $A$ if it is not constant on $A$, so the probability of segregation over $A$ is

$$
s_A = \sum_{B \in \mathcal{S}_A} \tilde p_B, \qquad \mathcal{S}_A = \{B \subseteq X : B \cap A \neq \emptyset,\ A \setminus B \neq \emptyset\},
$$

with $s_A = 0$ when $|A| \le 1$. Let $\mathbb{T}_k$ be the tangent numbers, $\tanh x = \sum_{k \ge 0} \mathbb{T}_k x^k/k!$.

**Theorem.** Values on even subsets determine all values: for every $A \subseteq X$ of odd cardinality

$$
s_A = \sum_{\substack{B \subset A\\ |B| \text{ even}}} \frac{\mathbb{T}_{|A|-|B|}}{2^{|A|-|B|}}\, s_B .
$$

## Expansion

For three taxa the odd-size formula reads $s_{abc} = (s_{ab} + s_{ac} + s_{bc})/2$: a bi-allelic site segregating on three taxa splits them $1{+}2$ and segregates on exactly two of the three pairs. The tangent numbers arise from inclusion–exclusion over even and odd subsets. The pairwise diversity $\pi$ is the average of $s_A$ over two-element sets, so these identities connect $\pi$-type and higher-order segregation statistics to the same underlying split structure.

## Sources

- David Bryant, Steffen Klaere, The link between segregation and phylogenetic diversity, arXiv:1008.4625 (2010). <https://doi.org/10.48550/arXiv.1008.4625>. Published version: Journal of Mathematical Biology 64(1-2) (2012), 149–162, <https://doi.org/10.1007/s00285-011-0409-5>; the arXiv version states this result as Theorem 1, part 2 (Section 2).
