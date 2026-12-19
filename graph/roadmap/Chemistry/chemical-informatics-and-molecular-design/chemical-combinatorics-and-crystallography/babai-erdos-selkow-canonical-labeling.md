# Babai-Erdos-Selkow Random Graph Canonical Labeling Theorem

Almost all graphs on $n$ vertices are canonically labeled by a simple degree-based refinement procedure that runs in linear time, the fraction of failures tending to zero as $n$ grows.

For $n\geq2$ let $\mathcal{G}_n$ be the set of all $2^{\binom{n}{2}}$ simple graphs on the vertex set $\{1,\dots,n\}$, and let $r=\lfloor3\log_2n\rfloor$. For $G\in\mathcal{G}_n$ with $r<n$, order the vertices as $v_1,\dots,v_n$ by nonincreasing degree. Say $G$ is good if (a) $\deg v_1>\deg v_2>\cdots>\deg v_r>\deg v_{r+1}$, so that each of $v_1,\dots,v_r$ is determined by its degree, and (b) the vectors $\bigl(1[v_iv_j\in E(G)]\bigr)_{i=1}^{r}$, for $j=r+1,\dots,n$, are pairwise distinct. For a good graph define its canonical labeling by labeling $v_1,\dots,v_r$ by rank of degree and the remaining vertices in the lexicographic order of their adjacency vectors to $v_1,\dots,v_r$.

**Theorem.** (i) For all sufficiently large $n$, the number of good graphs in $\mathcal{G}_n$ is at least $(1-n^{-1/7})\,2^{\binom{n}{2}}$. (ii) For good graphs $G,G'\in\mathcal{G}_n$, $G\cong G'$ if and only if their canonically relabeled graphs are equal, and the canonical labeling of a good graph, together with the test of goodness, can be computed in time linear in the number of vertices plus edges.

## Context

This result explains why simple invariant-based canonicalization methods, such as Morgan-type refinement in chemical databases, work so well on generic structures even though no fixed refinement handles all graphs; it initiated the study of average-case graph isomorphism.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (ii) is direct: in a good graph the top $r$ vertices are distinguished by their distinct degrees, which are isomorphism invariants, and the remaining vertices are distinguished by their adjacency vectors to these, so any isomorphism between good graphs must preserve the canonical order. Part (i) is probabilistic: in the uniform random graph the degrees are approximately normal with mean $(n-1)/2$ and standard deviation of order $\sqrt n$, and a careful estimate shows the top $r+1$ degrees are separated by gaps with probability $1-O(n^{-1/7})$, using local limit estimates for binomial sums and their weak dependence. Conditioned on the top-$r$ set, the adjacency vectors of the other vertices to it are nearly independent uniform vectors in $\{0,1\}^r$ with $2^r\geq n^3/2$ possibilities, so a union bound over pairs shows collisions are unlikely. Prerequisites are binomial local limit and tail estimates, the analysis of the joint distribution of the largest degrees, and the conditioning argument that decouples the top vertices from the remaining adjacencies.

## Sources

- [L. Babai, P. Erdos, S. M. Selkow, Random graph isomorphism, SIAM Journal on Computing 9 (1980) 628-635](https://doi.org/10.1137/0209047)
