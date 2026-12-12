# Polynomial kernel for multiway cut with unboundedly many terminals

Does Edge Multiway Cut, or Vertex Multiway Cut, in undirected graphs, parameterized by the cut size $k$ with the number of terminals unbounded, admit a polynomial kernel? Polynomial kernels are known when the number of terminals is a constant, and quasi-polynomial kernels for unboundedly many terminals.

In Edge Multiway Cut, an instance is an undirected graph $G = (V, E)$, a terminal set $T \subseteq V$ of any size and an integer $k \ge 0$, and it is a yes-instance if some $F \subseteq E$ with $|F| \le k$ leaves no path between two distinct terminals in $G - F$. In Vertex Multiway Cut the solution is a set $X \subseteq V \setminus T$ with $|X| \le k$ such that $G - X$ has no path between two distinct terminals. A kernelization runs in time polynomial in the input size and outputs an equivalent instance $(G', T', k')$ with

$$
|V(G')| + |E(G')| + k' \le g(k)
$$

for a computable $g$. The question asks, for each variant, whether there is a kernelization with $g(k) = k^{O(1)}$.

## What would settle it

A kernelization of size $k^{O(1)}$ would answer the question positively for that variant. A proof that no polynomial compression exists unless $\mathrm{NP} \subseteq \mathrm{coNP}/\mathrm{poly}$ would answer it negatively in the standard conditional sense.

## Status

As of 2026-12-12, the sources cited below pose this as an open question in the versions cited; this page does not certify its present status. Both variants are [fixed-parameter tractable](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md) in $k$. Kratsch and Wahlström give polynomial kernels of size $O(k^{s+1})$ when the number of terminals $s$ is a constant, via representative sets in matroids. Wahlström obtains quasi-polynomial kernels of size $k^{O(\log k)}$ for Edge Multiway Cut through quasi-polynomial multicut-mimicking networks and asks whether polynomial kernels exist. A November 2026 preprint by Eiben, Sharma and Wahlström claims a deterministic $k^{O(\log k)}$ kernel for Vertex Multiway Cut; it is an unrefereed preprint, and the polynomial question remains as posed. The [decision problem](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-cut/multiway-cut-dec.md) is NP-complete, so a kernel of size polynomial in $k$ with polynomially many terminals is the natural target.

## Depends on

- [The MULTIWAY CUT decision problem](../../../../TheoryOfComputation/np-completeness/graph-coloring-and-partitioning/multiway-cut/multiway-cut-dec.md)
- [Fixed-parameter tractable problems](../../../../TheoryOfComputation/complexity-classes/parameterized-complexity/fpt.md)

## Proof depends on

None.

## Sources

- S. Kratsch, M. Wahlström, "Representative Sets and Irrelevant Vertices: New Tools for Kernelization", FOCS 2012; Journal of the ACM 67(3) (2020), arXiv:1111.2195v1.
- M. Wahlström, "Quasipolynomial multicut-mimicking networks and kernels for multiway cut problems", ACM Transactions on Algorithms (2022), arXiv:2002.08825v1.
- E. Eiben, R. Sharma, M. Wahlström, "Quasi-polynomial-sized vertex multicut-mimicking networks and kernelization for Vertex Multiway Cut", arXiv:2611.07880v1 (unrefereed preprint).
