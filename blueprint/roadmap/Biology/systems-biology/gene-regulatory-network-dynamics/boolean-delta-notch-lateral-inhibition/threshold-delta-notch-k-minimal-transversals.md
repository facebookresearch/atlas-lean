# Threshold Delta–Notch: k-minimal transversals

This page is about a variant of the Boolean Delta–Notch model of lateral inhibition. In this variant, Notch in a cell becomes active only when enough neighbouring cells have high Delta. The page asks how the fixed points of this threshold model are described in terms of the graph of cells.

Let $\mathcal G$ be a finite undirected graph on the cells $C=\{1,\dots,L\}$ and let $\mathcal S(i)$ be the neighbours of $i$. Let $\mathbb B=\{0,1\}$, let $k$ be a positive integer, and let $\bar n_i=1-n_i$.

The full threshold system $F^k:\mathbb B^{2L}\to\mathbb B^{2L}$ acts on states $(n,d)$ (Notch and Delta levels). It sets $F^k_i(n,d)=1$ exactly when $|\{j\in\mathcal S(i): d_j=1\}|\ge k$, and $F^k_{i+L}(n,d)=\bar n_i$ for $i\in C$. It is updated asynchronously (one component at a time), and for $k=1$ it is the Boolean Delta–Notch system.

Eliminating the Delta variables gives the reduced system $N^k:\mathbb B^L\to\mathbb B^L$. It sets $N^k_i(n)=1$ exactly when $|\{j\in\mathcal S(i): n_j=0\}|\ge k$. A fixed point of a map $f$ is a state $x$ with $f(x)=x$.

A hypergraph on $C$ is given by a family of subsets of $C$, called its edges. A transversal of a hypergraph is a set $Q\subseteq C$ that has nonempty intersection with every edge. A $k$-subset of a set is a subset with exactly $k$ elements.

**Theorem.** If Notch in cell $i$ requires at least $k$ neighbours with high Delta, the fixed points of the reduced and full systems correspond to the $k$-minimal transversals of the hypergraph $\mathcal H(k)$ on $C$ whose edges are $\{i\}\cup H$ with $H$ a $k$-subset of $\mathcal S(i)$; a transversal $Q$ is $k$-minimal if $|\mathcal S(i)\cap Q|\le|\mathcal S(i)|-k$ for every $i\in Q$.

## Expansion

For the threshold variant, $N^k$ is a symmetric threshold network with nonnegative diagonal, so by Goles-Chacc et al. its asynchronous attractors are fixed points, and the same bookkeeping with $k$ neighbours yields transversals of $\mathcal H(k)$.

## Sources

- E. Tonello and H. Siebert, "Boolean analysis of lateral inhibition", Journal of Mathematical Biology 81(2) (2020) 463–486, <https://doi.org/10.1007/s00285-020-01515-9>, PMCID PMC7427764. Section 5, Theorem 5.1.
