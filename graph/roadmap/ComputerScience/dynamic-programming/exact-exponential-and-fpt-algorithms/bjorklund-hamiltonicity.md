# Björklund's theorem: O*(1.657^n) randomized algorithm for undirected Hamiltonicity

Undirected Hamiltonian Cycle can be decided strictly faster than the classical $O^*(2^n)$ dynamic-programming and inclusion–exclusion bound, in randomized time $O^*(1.657^n)$ using determinant sums over fields of characteristic $2$.

**Theorem (Björklund, 2010/2014).** Given an undirected graph $G = (V, E)$ on $n$ vertices, there exists a Monte Carlo randomized algorithm (with one-sided error: no false positives, failure probability at most $1/2$) that decides whether $G$ contains a Hamiltonian cycle in time

$$
O^*\!\left(1.657^n\right)
$$

and polynomial space (where $O^*(\cdot)$ suppresses factors polynomial in $n$). For bipartite graphs, the same algebraic technique achieves time $O^*(2^{n/2}) = O^*(1.415^n)$.

## Depends on

- [Counting Hamiltonian paths in O(2^n n^3) time and polynomial space](hamiltonian-path-counting.md)

## Proof depends on

- [Counting Hamiltonian paths in O(2^n n^3) time and polynomial space](hamiltonian-path-counting.md)

## Expansion

Formalize labeled cycle covers of $G$, the determinant polynomial over a finite field $\mathbb{F}_{2^k}$ of characteristic $2$ (where every cycle cover with at least one undirected cycle of length $\ge 3$ cancels in pairs with its reversed orientation, leaving only single-cycle/2-cycle covers after pinpointing a root edge), and the bipartite determinant-sum algorithm running in $O^*(2^{n/2})$ time. For general undirected graphs, construct Björklund's vertex-bipartition / partial-edge-contraction decomposition: find an inclusion-maximal set of disjoint triangles/paths or partition $V = V_1 \sqcup V_2$ with $|V_1| = \alpha n$, sum determinants over subsets of $V_1$ using Schwartz–Zippel polynomial identity testing over $\mathbb{F}_{2^k}$ ($2^k > 4n^2$), and optimize $\alpha$ to yield running time $O^*(1.657^n)$.

## Sources

- A. Björklund, "Determinant sums for undirected Hamiltonicity", *SIAM Journal on Computing* 43(1) (2014), 280–299 (conference version: *FOCS 2010*, 173–182).
