# Held-Karp Integrality Ratio of the Asymmetric TSP

Is the integrality ratio of the Held–Karp relaxation for the metric asymmetric traveling salesman problem exactly $2$? Instances with ratio approaching $2$ exist, the best proved upper bound is $22$, and the exact value is unknown.

An instance is a finite set $V$ with $n=|V|\ge2$ and costs $c:V\times V\to\mathbb{Q}_{\ge0}$ on ordered pairs $u\neq v$, satisfying the directed triangle inequality $c(u,w)\le c(u,v)+c(v,w)$. Let $\mathrm{OPT}(c)$ be the minimum cost of a directed Hamiltonian cycle. Write $\delta^+(S)$ and $\delta^-(S)$ for the arcs leaving and entering $S\subseteq V$. The Held–Karp value is

$$
\mathrm{HK}(c)=\min\Big\{\sum_{a}c_a x_a:\ x\ge0,\ x(\delta^+(\{v\}))=x(\delta^-(\{v\}))=1\ \forall v\in V,\ x(\delta^+(S))\ge1\ \forall\,\emptyset\neq S\subsetneq V\Big\}.
$$

The integrality ratio is

$$
\rho_{\mathrm{ATSP}}=\sup\Big\{\frac{\mathrm{OPT}(c)}{\mathrm{HK}(c)}:\ (V,c)\ \text{as above},\ \mathrm{HK}(c)>0\Big\}.
$$

The question: is $\rho_{\mathrm{ATSP}}=2$? More generally, determine $\rho_{\mathrm{ATSP}}$, known to lie in $[2,22]$.

## What would settle it

A rounding argument showing $\mathrm{OPT}(c)\le2\,\mathrm{HK}(c)$ for every metric instance would prove $\rho_{\mathrm{ATSP}}=2$. A family of instances with ratio bounded away above $2$ would refute it. Any upper bound below $22$ would be progress.

## Status

As of 2026-12-12, Charikar, Goemans and Karloff, and Traub and Vygen, leave the exact integrality ratio of the asymmetric Held–Karp relaxation open in the versions cited; this page does not certify its present status. Charikar, Goemans and Karloff construct instances whose ratio approaches $2$, so $\rho_{\mathrm{ATSP}}\ge2$, refuting the $4/3$ bound that had been conjectured for this case. Svensson, Tarnawski and Végh prove that $\rho_{\mathrm{ATSP}}$ is a constant, and Traub and Vygen improve the upper bound to $22$ together with a $(22+\varepsilon)$-approximation algorithm. For symmetric metric TSP the corresponding relaxation is studied on [this page](../../metric-k-center-steiner-tree-and-tsp/max-entropy-metric-tsp/subtour-lp-gap-below-three-halves.md).

## Depends on

- [The asymmetric traveling salesperson decision problem](../../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/asymmetric-traveling-salesperson-problem/asymmetric-tsp-dec.md)

## Proof depends on

None.

## Sources

- M. Charikar, M. X. Goemans and H. Karloff, "On the integrality ratio for the asymmetric traveling salesman problem", Mathematics of Operations Research 31(2) (2006) 245–252, [https://doi.org/10.1287/moor.1060.0191](https://doi.org/10.1287/moor.1060.0191).
- V. Traub and J. Vygen, "An improved approximation algorithm for ATSP", Proceedings of the 52nd ACM Symposium on Theory of Computing (STOC 2020); arXiv:1912.00670v1, [https://arxiv.org/abs/1912.00670v1](https://arxiv.org/abs/1912.00670v1), abstract.
- O. Svensson, J. Tarnawski and L. A. Végh, "A constant-factor approximation algorithm for the asymmetric traveling salesman problem", Journal of the ACM 67(6) (2020).
