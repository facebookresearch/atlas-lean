# Faigle–Kern–Kuipers: computing the nucleolus of minimum-cost spanning tree games is NP-hard

Computing the nucleolus of a minimum-cost spanning tree game, given the graph and rational edge costs, is NP-hard, although the core of such a game is always nonempty and contains the nucleolus.

**Theorem (Faigle, Kern and Kuipers, 1998).** A *minimum-cost spanning tree game* is given by a finite set $N = \{1, \dots, n\}$ of players, $n \ge 1$, a source $0 \notin N$, and nonnegative rational edge costs $c(e)$ on the complete graph on $N \cup \{0\}$, encoded in binary. The cost of a coalition $\emptyset \ne S \subseteq N$ is $C(S)$, the minimum cost of a spanning tree on $S \cup \{0\}$, and $C(\emptyset) = 0$. For a cost allocation $x \in \mathbb R^N$ with $x(N) = C(N)$, where $x(S) = \sum_{i \in S} x_i$, the *excess* of a coalition $S$ is $e(S, x) = x(S) - C(S)$, the amount by which $S$ is overcharged relative to its stand-alone cost. The *nucleolus* is the unique allocation $x$ with $x(N) = C(N)$ and $x_i \le C(\{i\})$ for every $i$ that lexicographically minimizes the vector of excesses of the nonempty proper coalitions, arranged in nonincreasing order. Since the core $\{x : x(N) = C(N),\ x(S) \le C(S) \text{ for all } S \subseteq N\}$ of such a game is nonempty, the nucleolus lies in the core. Computing the nucleolus of a minimum-cost spanning tree game from the graph and its edge costs is $\mathrm{NP}$-hard: a polynomial-time algorithm for it would yield a polynomial-time algorithm for an $\mathrm{NP}$-complete problem.

## Expansion

Existence and uniqueness of the nucleolus are Schmeidler's theorem, applied to the cost game, and the nucleolus lies in the least core, the set of allocations minimizing the largest excess; when the core is nonempty the least core lies inside it, so the nucleolus is a core allocation. The core is nonempty for every minimum-cost spanning tree game by Bird's allocation. The hardness proof is a polynomial-time reduction from an $\mathrm{NP}$-complete problem to the computation of the nucleolus: for the constructed graphs the nucleolus determines information whose computation is $\mathrm{NP}$-hard. The source's reduction and its correctness proof are the part of this node that a formalization must reproduce in full.

Key unstated prerequisites needed before this node is ready for formalization:

- Schmeidler's existence and uniqueness of the nucleolus, stated for cost games with the excess $x(S) - C(S)$.
- The least core and the inclusion of the nucleolus in the least core, hence in a nonempty core.
- Bird's core allocation for minimum-cost spanning tree games.
- The source's reduction, with the $\mathrm{NP}$-complete problem it starts from and the encoding of instances by graphs with rational costs.

## Depends on

- [Schmeidler's theorem: existence and uniqueness of the nucleolus](../nucleolus-and-ntu-games/schmeidlers-theorem-existence-and-uniqueness-of-the-nucleolus.md)
- [Nucleolus and prenucleolus](../nucleolus-and-ntu-games/nucleolus-and-prenucleolus.md)
- [Bird: minimum-cost spanning tree games have nonempty cores](spanning-tree-games-have-nonempty-core.md)

## Proof depends on

- [Schmeidler's theorem: existence and uniqueness of the nucleolus](../nucleolus-and-ntu-games/schmeidlers-theorem-existence-and-uniqueness-of-the-nucleolus.md)
- [Nucleolus and prenucleolus](../nucleolus-and-ntu-games/nucleolus-and-prenucleolus.md)
- [Bird: minimum-cost spanning tree games have nonempty cores](spanning-tree-games-have-nonempty-core.md)
- [Least core](../nucleolus-and-ntu-games/least-core.md)

## Sources

- Ulrich Faigle, Walter Kern and Jeroen Kuipers, "Note: Computing the nucleolus of min-cost spanning tree games is NP-hard", *International Journal of Game Theory* 27(3), 1998, 443–450, [https://doi.org/10.1007/s001820050083](https://doi.org/10.1007/s001820050083) (main theorem, stated in the title).
