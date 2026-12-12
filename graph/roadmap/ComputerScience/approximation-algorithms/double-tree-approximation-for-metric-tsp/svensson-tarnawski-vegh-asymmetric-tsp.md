# Svensson–Tarnawski–Végh theorem: constant-factor approximation for Asymmetric TSP

The Asymmetric Traveling Salesperson Problem (ATSP) on directed graphs satisfying the directed triangle inequality admits a polynomial-time constant-factor approximation, bounding the integrality gap of the Held–Karp LP relaxation by a universal constant.

**Theorem (Svensson, Tarnawski, and Végh, 2018/2020).** There exists a universal constant $C > 0$ (specifically $C = 506$ in Svensson, Tarnawski, and Végh, 2020) and a deterministic polynomial-time algorithm that, given any finite directed metric $(V, c)$ (nonnegative arc costs satisfying $c(u, w) \le c(u, v) + c(v, w)$), outputs a spanning Eulerian multigraph (equivalently, a Hamiltonian tour) of total cost at most $C \cdot \mathrm{LP}_{\mathrm{HK}}(V, c) \le C \cdot \mathrm{OPT}(V, c)$, where $\mathrm{LP}_{\mathrm{HK}}$ is the Held–Karp subtour-elimination linear relaxation.

In particular, the integrality gap of the Held–Karp LP for Asymmetric TSP is bounded by a universal constant.

## Depends on

- [Metric cost function](is-metric-cost.md)
- [Tour of a vertex list](is-tour.md)

## Proof depends on

- [Metric cost function](is-metric-cost.md)
- [Tour of a vertex list](is-tour.md)

## Expansion

Formalize the Asymmetric TSP Held–Karp LP relaxation and its dual, laminar families of tight dual cuts, and Svensson's local-connectivity / circulation-based reduction (from general ATSP to *node-weighted* and *vertebrate* instances). Formalize the Svensson–Tarnawski–Végh pipeline: (1) uncrossing optimal dual solutions to obtain a laminar family $\mathcal{L}$ of tight cuts; (2) reducing general ATSP instances via recursive contraction of tight cuts to irreducible / vertebrate pairs $(G, \mathcal{L})$ where a designated backbone path/cycle crosses every nontrivial cut; and (3) constructing a constant-factor subtour cover (Eulerian edge set) on vertebrate instances whose cost is bounded by $O(1)$ times the dual value.

## Sources

- O. Svensson, J. Tarnawski, and L. A. Végh, "A constant-factor approximation algorithm for the asymmetric traveling salesman problem", *Journal of the ACM* 67(6) (2020), Article 37 (conference version: *STOC 2018*, 204–213).
