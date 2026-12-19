# Kam–Ullman: monotone data flow analysis frameworks

For monotone frameworks over semilattices without infinite descending chains, Kildall's iteration converges to the maximum fixed point; a pass bound in terms of loop connectedness holds only under an extra rapidity condition, which characterizes it.

**Theorem (Kam and Ullman, 1976 and 1977).** A flow graph is $G = (N, E, n_0)$ with $N$ finite and every node reachable from $n_0$.

1. (Monotone frameworks.) Let $L$ be a meet semilattice with greatest element $\top$ in which every strictly descending chain is finite, let $F$ be a set of monotone maps $L \to L$ containing the identity and closed under composition, and let an instance assign $f_n \in F$ to each node $n$ and an entry value $\iota \in L$, where $n_0$ has no predecessors. The iterative algorithm that sets $A[n_0] = \iota$ and $A[n] = \top$ for $n \ne n_0$ and repeatedly replaces $A[n]$, for some $n \ne n_0$ whose equation fails, by $\bigwedge_{p \in \mathrm{pred}(n)} f_p(A[p])$ stops after finitely many updates, whatever the order of updates, and stops with the maximum fixed point $\mathrm{MFP}$ of the equations $A[n_0] = \iota$, $A[n] = \bigwedge_{p \in \mathrm{pred}(n)} f_p(A[p])$. Moreover $\mathrm{MFP}(n) \le \mathrm{MOP}(n)$, the meet over all paths from $n_0$ to $n$ of the composite of the node functions along the path (excluding $n$) applied to $\iota$, with equality when every $f \in F$ is distributive.
2. (Rapid frameworks and the $d + 3$ bound.) Let $L$ be a meet semilattice with a zero element $0$ (so $0 \wedge x = 0$ for all $x$) in which, for each $x$, the strictly descending chains starting at $x$ have bounded length, and let $F$ be an admissible set of maps: each $f \in F$ distributes over $\wedge$, $F$ contains the identity and is closed under composition, and every $x \in L$ is a finite meet $\bigwedge_{h \in H} h(0)$ with $H \subseteq F$. Number the nodes $1, \dots, k$ in reverse postorder of a depth-first spanning tree $T$ rooted at $n_0 = 1$, call an edge $(a, b)$ a back edge when $b$ is an ancestor of $a$ in $T$ (possibly $a$ itself), and let $d(G, T)$ be the largest number of back edges on a cycle-free path of $G$. Algorithm K sets $A[1] = 0$, performs one pass $A[j] = \bigwedge f_q(A[q])$ over the predecessors $q$ of $j$ joined to $j$ by edges that are not back edges, for $j = 2, \dots, k$ in order, and then repeats passes $j = 2, \dots, k$ over all predecessors until a pass changes nothing; $n$ iterations means the first pass followed by $n - 1$ repeated passes. Then Algorithm K halts after at most $d(G, T) + 3$ iterations for every instance of the framework and every reverse-postorder numbering if and only if

$$
\forall f, g \in F \;\; \forall x \in L : \quad f(g(0)) \ge g(0) \wedge f(x) \wedge x ,
$$

where $a \ge b$ means $a \wedge b = b$.

## Expansion

Part 1 is the iteration argument for monotone maps: every update moves $A$ down in the product order, $A$ stays above every fixed point, and the finite-descending-chain condition stops the iteration; the comparison with the meet over all paths is the fixed-point versus meet-over-paths theorem, stated in the dual (join) convention on its own page. The meet-over-all-paths solution itself is not computable for general monotone frameworks, which is a separate theorem: [Undecidability of the meet-over-all-paths solution for monotone frameworks](../../../computer-systems/compiler-optimization-and-polyhedral-analysis/kam-ullman-undecidability-of-meet-over-all-paths.md).

Part 2 needs its own hypotheses: in the setting of part 1 no pass bound depending only on the graph holds, even for distributive maps, since an entry node feeding a node with a self-loop whose transfer map lowers its argument by one step of a long chain needs as many passes as the chain is long. Under admissibility, after $n$ iterations $A[j]$ is the meet of $f_P(0)$ over the paths $P$ from $1$ to $j$ with at most $n - 1$ back edges (Kam–Ullman's Lemma 2), so the algorithm halts after $n$ iterations exactly when every path value is already bounded below by a finite meet of values of paths with fewer back edges (Lemma 3). Condition $(*)$ lets one shorten any path with more than $d + 1$ back edges by cutting out a cycle, which gives the "if" direction; for the converse, a violation of $(*)$ is turned into an instance on which Algorithm K needs more than $d(G, T) + 3$ iterations.

Key unstated prerequisites needed before this node is ready for formalization:

- Meet semilattices with the finite-descending-chain or bounded-chain condition, monotone and distributive maps, and the equation system of an instance.
- The iterative algorithm and its termination at the maximum fixed point, and the meet-over-all-paths solution.
- Depth-first spanning trees, reverse postorder, back edges and the loop-connectedness parameter $d(G, T)$.
- Algorithm K, the path characterization of its iterates, and the path-shortening argument from condition $(*)$.

## Depends on

- [The meet-over-all-paths solution versus the fixed-point solution](../meet-over-all-paths-versus-the-fixed-point.md)
- [Monotone frameworks and the work-list algorithm](../monotone-frameworks-and-the-worklist-algorithm.md)
- [Decreasing finish order](../../../graph-algorithms/traversal-and-connectivity/depth-first-search/decreasing-finish.md)

## Proof depends on

- [The meet-over-all-paths solution versus the fixed-point solution](../meet-over-all-paths-versus-the-fixed-point.md)
- [Monotone frameworks and the work-list algorithm](../monotone-frameworks-and-the-worklist-algorithm.md)
- [Decreasing finish order](../../../graph-algorithms/traversal-and-connectivity/depth-first-search/decreasing-finish.md)
- [Kleene iteration from the bottom stabilizes on a finite partial order](../../dataflow-analysis-by-kleene-iteration/kildall-stabilizes.md)

## Sources

- J. B. Kam and J. D. Ullman, "Global data flow analysis and iterative algorithms", *Journal of the ACM* 23(1) (1976), 158–171, [https://doi.org/10.1145/321921.321938](https://doi.org/10.1145/321921.321938) (Section 2 for depth-first spanning trees and loop connectedness, Section 3 for admissible frameworks, Section 4 for Algorithm K with Lemmas 2 and 3, Theorem 2 in Section 5 for the $d(G) + 3$ characterization).
- J. B. Kam and J. D. Ullman, "Monotone data flow analysis frameworks", *Acta Informatica* 7(3) (1977), 305–317, [https://doi.org/10.1007/BF00290339](https://doi.org/10.1007/BF00290339) (monotone frameworks, convergence of the iterative algorithm to the maximum fixed point and its comparison with the meet-over-all-paths solution).
