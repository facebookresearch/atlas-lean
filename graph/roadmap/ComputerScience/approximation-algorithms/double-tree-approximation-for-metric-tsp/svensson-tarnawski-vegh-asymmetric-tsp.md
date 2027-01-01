# Svensson–Tarnawski–Végh theorem: constant-factor approximation for Asymmetric TSP

The Asymmetric Traveling Salesperson Problem (ATSP) on directed metrics admits a polynomial-time constant-factor approximation, bounding the integrality gap of the asymmetric Held–Karp linear programming relaxation by a universal constant.

**Theorem (Svensson, Tarnawski, and Végh, 2018/2020).** Let $(V, c)$ be a finite *directed metric*—a finite vertex set $V$ with at least two elements and nonnegative real arc costs $c : V \times V \to \mathbb{R}_{\ge 0}$ satisfying $c(v, v) = 0$ and the directed triangle inequality $c(u, w) \le c(u, v) + c(v, w)$ for all $u, v, w \in V$ (without requiring symmetry $c(u, v) = c(v, u)$). Let $\mathrm{LP}_{\mathrm{HK}}(V, c)$ be the optimum of the asymmetric Held–Karp subtour-elimination linear program:

$$
\min \sum_{(u, v)} c(u, v) x_{u, v} \quad \text{subject to} \quad x \ge 0,\; x(\delta^+(v)) = x(\delta^-(v)) = 1 \;(\forall v \in V),\; x(\delta^+(S)) \ge 1 \;(\forall \emptyset \neq S \subsetneq V).
$$

There exists a universal constant $C > 0$ (specifically $C = 506$ in Svensson, Tarnawski, and Végh, 2020) and a deterministic polynomial-time algorithm that, given $(V, c)$, outputs a connected spanning Eulerian multigraph (equivalently, by shortcutting, a directed Hamiltonian tour) of total cost at most $C \cdot \mathrm{LP}_{\mathrm{HK}}(V, c) \le C \cdot \mathrm{OPT}(V, c)$.

## Depends on

- [Length of a tour in the asymmetric TSP](../../../TheoryOfComputation/np-completeness/paths-cycles-and-subgraphs/hamiltonian-longest-and-induced-cycles-and-tours/asymmetric-traveling-salesperson-problem/tour-length.md)

## Proof depends on

None.

## Expansion

Add planned prerequisite pages for finite directed metrics and the asymmetric Held–Karp LP relaxation $\mathrm{LP}_{\mathrm{HK}}$ and its dual (distinct from symmetric metric costs). Formalize the Svensson–Tarnawski–Végh pipeline: (1) uncrossing optimal dual solutions to obtain a laminar family $\mathcal{L}$ of tight cuts; (2) reducing general ATSP instances via recursive contraction of tight cuts to irreducible / vertebrate pairs $(G, \mathcal{L})$ where a designated backbone crosses every nontrivial cut in the laminar family $\mathcal{L}$ (it need not span the instance, so it can miss other cuts); and (3) constructing a constant-factor subtour cover (Eulerian edge set) on vertebrate instances whose cost is bounded by $O(1)$ times the dual value.

## Sources

- O. Svensson, J. Tarnawski, and L. A. Végh, "A constant-factor approximation algorithm for the asymmetric traveling salesman problem", *Journal of the ACM* 67(6) (2020), Article 37 (conference version: *STOC 2018*, 204–213).
