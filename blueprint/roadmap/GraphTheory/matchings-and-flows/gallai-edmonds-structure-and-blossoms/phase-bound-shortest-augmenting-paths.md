# Phase bound for shortest-augmenting-path matching algorithms in general graphs

Let $G$ be a finite simple graph on $n$ vertices, not necessarily bipartite, with matching number $s$. Consider a run of matchings $M_0, M_1, \dots$ of $G$ with $M_0 = \emptyset$, in which each $M_{i+1}$ arises from $M_i$ by augmenting along an inclusion-maximal family of vertex-disjoint shortest augmenting paths of $M_i$. A phase in which $M_i$ has no augmenting path leaves the matching unchanged, so the run keeps the same maximum matching at every later index. Lengths count edges.

Then every augmenting path of $M_{i+1}$ is strictly longer than every shortest augmenting path of $M_i$; this compares only augmenting paths that exist. Some $t \le \lceil \sqrt{s} \, \rceil + \lfloor \sqrt{s} \, \rfloor$ has $|M_t| = s$ and $M_i = M_t$ for all $i \ge t$, and

$$
\lceil \sqrt{s} \, \rceil + \lfloor \sqrt{s} \, \rfloor \le 2\sqrt{s} + 1 \le \sqrt{2n} + 1 .
$$

If $G$ is bipartite, some $t \le 2\sqrt{n}$ has the same property. In particular, a graph of matching number zero needs zero augmentation phases.

## Expansion

Statement prerequisites:

- [Augmenting path](../berge-s-lemma/is-augmenting-walk.md)

Proof prerequisites:

- [Augmenting after a shortest augmentation (Hopcroft–Karp, Theorem 2)](../berge-s-lemma/length-add-card-inter-le.md)
- [A short augmenting path exists (Hopcroft–Karp, Corollary 2)](../berge-s-lemma/exists-is-augmenting-walk-length-le.md)
- [Disjoint augmenting paths in a symmetric difference (Hopcroft–Karp, Theorem 1)](../berge-s-lemma/exists-disjoint-augmenting-walks.md)

## Sources

- J. E. Hopcroft, R. M. Karp, "An n^{5/2} algorithm for maximum matchings in bipartite graphs", SIAM Journal on Computing 2 (1973).
- N. Blum, "Maximum Matching in General Graphs Without Explicit Consideration of Blossoms Revisited", arXiv:1509.04927, Section 3 (Hopcroft and Karp's $O(\sqrt{n})$ phase bound in general graphs).
- U. Zwick, "Lecture notes on: Maximum matching in bipartite and non-bipartite graphs", Tel Aviv University, Section 5 (Lemma 5.1 in arbitrary graphs and Theorem 5.3: at most $2\sqrt{n}$ phases in bipartite graphs).
- S. Micali, V. V. Vazirani, "An O(sqrt(|V|) |E|) algorithm for finding maximum matching in general graphs", FOCS (1980).
- The sources state the $O(\sqrt{n})$ phase count in general graphs and the $2\sqrt{n}$ bound in bipartite graphs; the bound $\lceil \sqrt{s} \, \rceil + \lfloor \sqrt{s} \, \rfloor$ is derived here from the three Hopcroft–Karp lemmas.
