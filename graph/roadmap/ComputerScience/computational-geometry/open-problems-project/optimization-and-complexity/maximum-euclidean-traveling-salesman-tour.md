# Maximum Euclidean traveling salesman tour

Let $C$ be a set of $n \ge 3$ points, the *cities*, in the plane $\mathbb{R}^2$, with the Euclidean distance $d(c, c') = \lVert c - c' \rVert$ between any two of them. A *tour* is an ordering $c_{\pi(1)}, c_{\pi(2)}, \dots, c_{\pi(n)}$ of the cities, that is, a Hamiltonian cycle of the complete graph on $C$; its *length* is

$$
\sum_{i=1}^{n-1} d(c_{\pi(i)}, c_{\pi(i+1)}) + d(c_{\pi(n)}, c_{\pi(1)}).
$$

Every tour is allowed: the edges of a tour may cross one another. The **maximum Euclidean traveling salesman problem** asks for a tour of greatest length.

## Depends on

- [Graph with a Hamiltonian cycle](../../../../GraphTheory/paths-cycles-connectivity/hamiltonian-cycles/has-hamiltonian-cycle.md)

## Sources

- A. Barvinok, S. P. Fekete, D. S. Johnson, A. Tamir, G. J. Woeginger and R. Woodroofe, "The geometric maximum traveling salesman problem", *Journal of the ACM* 50 (2003), 641–664, doi:[10.1145/876638.876640](https://doi.org/10.1145/876638.876640); author copy arXiv:cs/0204024v2, Section 1: "In the Traveling Salesman Problem (TSP), the input consists of a set C of cities together with the distances d(c, c′) between every pair of distinct cities c, c′ ∈ C. The goal is to find an ordering or tour of the cities that minimizes (Minimum TSP) or maximizes (Maximum TSP) the total tour length. Here the length of a tour cπ(1), cπ(2), . . . , cπ(n) is $\sum_{i=1}^{n-1} d(c_{\pi(i)}, c_{\pi(i+1)}) + d(c_{\pi(n)}, c_{\pi(1)})$."; Euclidean distances are among the norms it considers.
- [The Open Problems Project, problem 49](https://topp.openproblem.net/p49), source file `Problems/P.000049` at revision [e82a6ed](https://github.com/edemaine/topp/tree/e82a6ed90c6e5ee6f6b8b3ad16b356f570864d4d/Problems): Statement ("a tour of maximum Euclidean length for a planar point set").
