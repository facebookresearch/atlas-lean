# Ibaraki-Kameda: optimal nested-loop join ordering is NP-complete in general and polynomial for tree queries

For a nested-loops program with sorted relations and page pointers, choosing a nesting order that minimizes the expected number of page fetches is NP-hard. For tree queries, under the paper's small-selectivity approximation of the cost, an optimal order is found by rank-based chain merging in O(n² log n) time.

**Theorem (Ibaraki and Kameda, 1984).** A conjunctive query references relations $R_1, \dots, R_n$. After single-relation predicates are applied, $R_i$ has $N_i$ tuples of $t_i$ bytes on $M_i = N_i t_i / s$ pages of $s$ bytes. Its join predicates have the form $R_k.a\ \theta\ R_i.b$ with $\theta \in \{=, \le, \ge, <, >\}$ and selectivity $f_P$. Relations are nonempty, so $N_i \ge 1$ and $M_i \ge 1$, the merge fan-in is an integer $z \ge 2$, and every selectivity satisfies $0 < f_P \le 1$. The cost model adopts, as a convention of the model, the *product rule*, which the source obtains from its uniformity and independence assumptions of §2: the expected number of tuple combinations of $R_1, \dots, R_{i-1}$ satisfying all join predicates among them is $F_{i-1} N_1 \cdots N_{i-1}$, where $F_{i-1}$ is the product of their selectivities. This is an assumption on the joint behaviour of the predicate events, exact when those events are mutually independent under the uniform distribution on tuple combinations; it does not follow from independence and uniformity of the attribute values alone. For instance, with independent uniform binary attributes $A, B, C$ and the three predicates $A = B$, $B = C$, $A = C$, each selectivity is $1/2$ but all three hold with probability $1/4$, not $1/8$; and with independent uniform $A, B, C \in \{0, \dots, 4\}$, $\Pr[A < B] = \Pr[B < C] = 2/5$ while $\Pr[A < B < C] = 2/25$. All results below are about the cost defined by this model.

The evaluation program is the paper's nested-loops program in a nesting order $R_1, \dots, R_n$, with $R_1$ outermost. Every $R_i$ with $i \ge 2$ is joined to an earlier $R_k$ through one chosen predicate $P_i$, which together form a spanning tree compatible with the order. $R_i$ is sorted on the attribute of $P_i$ and indexed by first/last page pointers stored with the tuples of $R_k$, so only pages of $R_i$ containing matching tuples are fetched. The expected number of page fetches from $R_i$ is $H_i$ of equation (4.5), with $H_1 = M_1$. The total cost is

$$
\mathrm{Cost} = \sum_{i=1}^{n} \big( H_i + S(P_i) \big),
$$

where $S(P_i) = 2 \lceil M_i \log_z M_i \rceil$ is the cost of a $z$-way merge sort of $R_i$, or $0$ if $i = 1$ or $R_i$ is already sorted on the needed attribute. Then:

1. (Appendix.) Minimizing this cost over all nesting orders and compatible spanning trees is $\mathsf{NP}$-hard, and so is minimizing $(H_n, \dots, H_1)$ lexicographically. Hardness holds already when all selectivities equal $1/2$ and all relations have equal sizes, equal attribute ranges, and no presorting. The source also states membership in $\mathsf{NP}$.

2. (§6.) Let the query graph be a tree, and let $H_i$ be replaced by its approximation (4.9), $H_i \approx F_{i-1} f_{P_i} N_1 \cdots N_{i-1} M_i$, which the source justifies when $f_{P_i} \le 1/50$, $I_{i-1} \le 0.1$, $r_k \ge 10$ and $s/t_k \ge 10$. Here $I_{i-1} = F_{i-1} N_1 \cdots N_{i-1} / (M_1 \cdots M_{i-1})$ is the expected number of matching tuple combinations per page combination (4.1), and $r_k$ is the number of distinct values of the join attribute of the parent $R_k$. Assume also that $N_i/M_i$ is the same for every relation. Fix a root $R_1$. The admissible orders are those that list each relation after its parent in the tree rooted at $R_1$, so every prefix is connected and no cross products arise. Minimizing the cost over these orders is then equivalent to minimizing the recursive cost: $C(\Lambda) = 0$, $C(R_i) = f_{P_i} N_i$, $C(S_1 S_2) = C(S_1) + T(S_1)\, C(S_2)$, with $T(R_{i_1} \cdots R_{i_k}) = \prod_j f_{P_{i_j}} N_{i_j}$ and $T(\Lambda) = 1$. Since every $f_{P_i} N_i > 0$, $C(S) > 0$ for every nonempty sequence $S$, so the rank $r(S) = (T(S) - 1)/C(S)$ is defined for every nonempty $S$; the cost has the adjacent-sequence-interchange property with this rank: for admissible $A S_1 S_2 B$ and $A S_2 S_1 B$ with $S_1, S_2$ nonempty, $C(A S_1 S_2 B) \le C(A S_2 S_1 B)$ if and only if $r(S_1) \le r(S_2)$ (Lemma 6.1). Algorithm B, which repeatedly normalizes and merges the two chains of a wedge by rank, outputs an optimal admissible order for the fixed root in $O(n \log n)$ time. Running it for every root gives $O(n^2 \log n)$. These bounds are the source's operation counts and include no bit-level accounting of the real-valued ranks.

## Expansion

The cost model is built in §§2–4. The product rule gives the expected number $I_{i-1}$ of matching tuple combinations per page combination of $R_1, \dots, R_{i-1}$ (4.1). From $I_{i-1}$, (4.2) and (4.3) give the expected numbers of distinct tuples and distinct join values on a page of $R_k$. Since only pages between the two pointers are fetched, (4.4)–(4.5) give $H_i$. The Appendix reduces CLIQUE to the lexicographic problem through the selectivity diagram, and then to the sum (4.7) by making the page counts large.

For tree queries with the root fixed, each non-root relation has a unique predicate to its parent. So the sorting costs are constant, and the objective is $\sum_{i \ge 2} H_i / N_1$ (6.1). Under (4.9) and a common ratio $N_i / M_i$, this is a constant multiple of the recursive $C$. The interchange identity $C(A S_1 S_2 B) - C(A S_2 S_1 B) = T(A)\, C(S_1)\, C(S_2)\, [r(S_1) - r(S_2)]$, in which $T(A) > 0$ and $C(S_1), C(S_2) > 0$, proves Lemma 6.1. The tree constraints are series-parallel once a dummy sink is added, so the sequencing theory of Monma–Sidney and Lawler for functions with the adjacent-sequence-interchange property applies. This theory is cited by the source and has no graph page, so it is named here as a missing lemma.

The general heuristic, Algorithm A of §5, is a lexicographic greedy method. It is not claimed to be optimal. The different output-cardinality ($C_{\mathrm{out}}$) objective for left-deep join orders has its own hardness theorem, [OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS is NP-complete](../../../TheoryOfComputation/np-completeness/databases-and-concurrency/storage-registers-and-deadlock/optimal-left-deep-join-tree-cross-products-np-complete.md). That result is context here and is not part of this 1984 page-fetch statement.

Key unstated prerequisites needed before this node is ready for formalization:

- The nested-loops program with sorted relations and page pointers (§3), the product rule for selectivities as a model assumption, and the expected page-fetch formulas (4.1)–(4.7) with the approximation (4.9).
- Missing lemma: NP-completeness of CLIQUE, and the Appendix transformation to selectivity diagrams.
- Missing lemma: optimal sequencing under series-parallel precedence constraints for cost functions with the adjacent-sequence-interchange property (Monma–Sidney; Lawler's $O(n \log n)$ implementation).
- Lemma 6.1 and the correctness of Algorithm B (wedges, NORMALIZE, merging by rank).

## Depends on

- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)
- [OPTIMAL LEFT-DEEP JOIN TREE WITH CROSS PRODUCTS is NP-complete](../../../TheoryOfComputation/np-completeness/databases-and-concurrency/storage-registers-and-deadlock/optimal-left-deep-join-tree-cross-products-np-complete.md)

## Proof depends on

- [The complexity class NP](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/np.md)
- [The complexity class P](../../../TheoryOfComputation/complexity-classes/the-classes-p-np-and-conp/p.md)

## Sources

- T. Ibaraki and T. Kameda, "On the optimal nesting order for computing N-relational joins", *ACM Transactions on Database Systems* 9(3) (1984), 482–502, [doi:10.1145/1270.1498](https://doi.org/10.1145/1270.1498). Locators follow the journal version: §2 (notation and independence and uniformity assumptions), §3 (nesting structure and pointers), §4 equations (4.1)–(4.9) and §4.1 (approximations), §5 (Algorithm A), §6 ((6.1), the recursive cost, rank (6.2), Lemma 6.1, Algorithm B and its $O(n \log n)$ and $O(n^2 \log n)$ bounds), Appendix (NP-completeness via CLIQUE).
