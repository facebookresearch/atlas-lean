# Maximum Euclidean traveling salesman problem

Let $C$ be a set of $n \ge 3$ points, the *cities*, in the plane $\mathbb{R}^2$, with the Euclidean distance $d(c, c') = \lVert c - c' \rVert$ between any two of them. Label the cities $C = \{c_1, \dots, c_n\}$. A *[tour](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/is-tour.md)* is given by a permutation $\pi$ of $\{1, \dots, n\}$, visiting $c_{\pi(1)}, \dots, c_{\pi(n)}$ and returning to $c_{\pi(1)}$. It traces a [Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md) of the complete graph on $C$; orderings that differ by a rotation or a reversal trace the same cycle and have the same length. Its *[length](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/tour-cost.md)* is

$$
\sum_{i=1}^{n-1} d(c_{\pi(i)}, c_{\pi(i+1)}) + d(c_{\pi(n)}, c_{\pi(1)}).
$$

Every tour is allowed: the edges of a tour may cross one another. The **maximum Euclidean traveling salesman problem** asks for a tour of greatest length.

## Depends on

- [Tour of a vertex list](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/is-tour.md)
- [Cost of a closed tour](../../../approximation-algorithms/double-tree-approximation-for-metric-tsp/tour-cost.md)

## Sources

- A. Barvinok, S. P. Fekete, D. S. Johnson, A. Tamir, G. J. Woeginger and R. Woodroofe, "The geometric maximum traveling salesman problem", *Journal of the ACM* 50 (2003), 641–664, doi:[10.1145/876638.876640](https://doi.org/10.1145/876638.876640); author copy arXiv:cs/0204024v2, Section 1: "In the Traveling Salesman Problem (TSP), the input consists of a set $C$ of cities together with the distances $d(c, c')$ between every pair of distinct cities $c, c' \in C$. The goal is to find an ordering or tour of the cities that minimizes (Minimum TSP) or maximizes (Maximum TSP) the total tour length. Here the length of a tour $c_{\pi(1)}, c_{\pi(2)}, \dots, c_{\pi(n)}$ is $\sum_{i=1}^{n-1} d(c_{\pi(i)}, c_{\pi(i+1)}) + d(c_{\pi(n)}, c_{\pi(1)})$."; the Euclidean norm is among the norms it considers.
- [The Open Problems Project, problem 49](https://topp.openproblem.net/p49), source file `Problems/P.000049` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("a tour of maximum Euclidean length for a planar point set").
