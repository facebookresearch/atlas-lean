# Parameter subspace for retained compartmental leaks

**Definition (Bortner and Meshkat, subspace in Lemma 5.9).** Let $G=(V,E)$ be a finite simple loopless directed graph, and let $L\subseteq V$ be the set of vertices where leaks are retained. In the model with a leak at every vertex, write $A\in\mathbb R^{|V|+|E|}$ for the coordinate vector with diagonal entries $(a_{ii})_{i\in V}$ and transfer entries $(a_{ji})_{(i\to j)\in E}$. Here $a_{ji}$ is the rate from $i$ to $j$, and $a_{ji}=0$ when $j\ne i$ and $i\to j$ is not an edge. The parameter subspace for $L$ is

$$
\Lambda_L=\left\{A\in\mathbb R^{|V|+|E|}: a_{ii}=-\sum_{\substack{j\in V\\j\ne i}}a_{ji}\ \text{for every }i\in V\setminus L\right\}.
$$

At a vertex with no leak, the diagonal is the negative sum of the outgoing transfer rates. These equations impose no constraint on the diagonals at vertices in $L$.

## Depends on

- [Is Compartmental Matrix](../../../parameter-estimation-for-dynamic-models/model-reduction-and-identifiability/transfer-function-test-for-structural-identifiability/is-compartmental-matrix.md)

## Sources

- Cashous Bortner and Nicolette Meshkat, *Identifiable paths and cycles in linear compartmental models*, arXiv:2010.07203v2 (2021), Section 5, Lemma 5.9, p. 33. <https://arxiv.org/abs/2010.07203v2>
