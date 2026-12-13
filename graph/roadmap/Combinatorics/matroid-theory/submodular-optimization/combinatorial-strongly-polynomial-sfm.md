# Combinatorial strongly polynomial submodular function minimization

Arbitrary submodular set functions on a finite ground set of size $n$ can be minimized in strongly polynomial time $\operatorname{poly}(n)$ using only value-oracle queries and combinatorial operations on convex combinations of greedy extreme bases, without the ellipsoid method.

Let $E$ be a finite set of size $n \ge 1$ and let $f : 2^E \to \mathbb{R}$ be a submodular function with $f(\emptyset) = 0$ accessed through a value oracle.

1. (**Cunningham's augmenting-path framework**) Maintain $x = \sum_i \lambda_i b_i \in B(f)$ as a convex combination of at most $n$ greedy extreme bases $b_i \in B(f)$ associated with linear orderings $\pi_i$ (by Carathéodory's theorem). Form the union exchange digraph $D$ with an arc $u \to v$ whenever $u$ precedes $v$ in at least one active ordering $\pi_i$, and let $P = \{e : x_e > 0\}$ and $N = \{e : x_e < 0\}$. Pushing flow along shortest augmenting paths from $P$ to $N$ in $D$ increases $x^-(E)$ (terminating in pseudo-polynomial time for integer-valued $f$); once no directed path from $P$ to $N$ exists, the set $S^*$ of all elements that can reach $N$ in $D$ satisfies $f(S^*) = x^-(E)$ and attains $\min_{S \subseteq E} f(S)$.

2. (**Iwata–Fleischer–Fujishige and Schrijver strongly polynomial SFM**) Combinatorial scaling with augmenting paths (Iwata–Fleischer–Fujishige 2001) and lexicographic distance-label refinements of Cunningham's framework (Schrijver 2000) compute an exact minimizer $S^* \in \arg\min_{S \subseteq E} f(S)$ and an optimal dual base $x^* \in B(f)$ with $x^{*-}(E) = f(S^*)$ in $\operatorname{poly}(n)$ value-oracle calls and arithmetic operations, completely independent of the magnitude of $f$.

## Expansion

A complete expansion breaks this frontier umbrella node into modular sub-results:

- **Exchange capacity and exchange graph of a greedy extreme base** (Cunningham 1985; Fujishige Ch. 3): for $b \in B(f)$ associated with a linear ordering $\pi$, when $u$ precedes $v$ in $\pi$ the swap $b + \alpha(\chi^v - \chi^u)$ (decreasing $u$ and increasing $v$, pushing flow from $P$ toward $N$) remains in $B(f)$ up to the exact exchange capacity $\tilde{c}(b, u, v) = \min \{ f(S) - b(S) : v \in S,\; u \notin S \}$.
- **Augmenting-path optimality certificate** (Cunningham 1985): if $x = \sum_i \lambda_i b_i \in B(f)$ admits no directed path from $P = \{e : x_e > 0\}$ to $N = \{e : x_e < 0\}$ in the union exchange digraph $D$, then the set $S^*$ of elements that can reach $N$ in $D$ is downward closed in every active ordering $\pi_i$ (hence tight for every $b_i$), disjoint from $P$, and contains $N$, giving $f(S^*) = x(S^*) = x^-(E) = \min_S f(S)$.
- **Schrijver's lexicographic distance-label algorithm** (Schrijver 2000): maintaining valid distance labels on the active orderings and performing adjacent-element exchanges terminates in $O(n^7)$ oracle calls and $O(n^8)$ arithmetic operations.
- **Iwata–Fleischer–Fujishige scaling and strongly polynomial reduction** (IFF 2001): weakly polynomial $\delta$-scaling using augmenting paths on a relaxed base polyhedron in $O(n^5 \log M)$ oracle calls, paired with element-fixing and contraction reductions eliminating dependence on $\log M$ to yield a strongly polynomial bound.

## Depends on

- [Polymatroids and submodular base polyhedra](../matroid-polytopes-and-polymatroids/polymatroid-and-base-polyhedron.md)
- [Edmonds' submodular function minimization duality theorem](edmonds-submodular-minimization-duality.md)

## Proof depends on

- [Edmonds' submodular function minimization duality theorem](edmonds-submodular-minimization-duality.md)
- [Edmonds' polymatroid greedy theorem](../matroid-polytopes-and-polymatroids/edmonds-polymatroid-greedy-theorem.md)

## Sources

- W. H. Cunningham, "On submodular function minimization", *Combinatorica* 5(3) (1985), 185–192, <https://doi.org/10.1007/BF02579361>
- A. Schrijver, "A combinatorial algorithm minimizing submodular functions in strongly polynomial time", *Journal of Combinatorial Theory, Series B* 80(2) (2000), 346–355, <https://doi.org/10.1006/jctb.2000.1989>
- S. Iwata, L. Fleischer, and S. Fujishige, "A combinatorial strongly polynomial algorithm for minimizing submodular functions", *Journal of the ACM* 48(4) (2001), 761–777, <https://doi.org/10.1145/502090.502096>
- S. Fujishige, *Submodular Functions and Optimization*, 2nd ed., Annals of Discrete Mathematics 58, Elsevier, 2005, §14, <https://www.sciencedirect.com/bookseries/annals-of-discrete-mathematics/vol/58>
