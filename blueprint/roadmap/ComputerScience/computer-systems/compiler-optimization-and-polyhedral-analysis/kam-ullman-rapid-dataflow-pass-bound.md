# Kam–Ullman pass bound for rapid dataflow frameworks

In reverse-postorder round-robin iteration of Kildall's dataflow algorithm, a distributive dataflow framework halts within $d(G, T) + 3$ passes on every flow graph $G$ of DFST loop connectedness $d(G, T)$ if and only if its transfer functions satisfy the Kam–Ullman rapidity condition.

Let $D = (L, \wedge, F)$ be a distributive dataflow framework on a *bounded* meet-semilattice $L$ (meaning for every $x \in L$, all chains descending from $x$ have bounded length) with a least element $0$ (in Kam and Ullman's meet convention, dual to the join convention of [monotone frameworks](../../programming-language-semantics/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md)), where $F$ is an admissible set of distributive transfer functions closed under composition and containing the identity. For a finite flow graph $G = (N, E, n_0)$ in which every node is reachable from $n_0$ and a depth-first spanning tree (DFST) $T$ of $G$, the *loop connectedness* $d(G, T)$ is the maximum number of DFST back edges appearing on any cycle-free path in $G$.

The framework $D$ is *rapid* (Kam–Ullman condition $(*)$) if for all $f, g \in F$ and all $x \in L$,

$$
f\bigl(g(0)\bigr) \ge g(0) \wedge f(x) \wedge x.
$$

When $L$ has a greatest element $1$, this is equivalent to condition $(**)$: $f(g(0)) \ge g(0) \wedge f(1)$ for all $f, g \in F$.

**Theorem (Kam and Ullman, 1976).**

1. **Sufficiency (Theorem 2, \"if\" direction; exactness by Theorem 1).** If $D$ satisfies condition $(*)$, then for every flow graph $G$, every DFST $T$ of $G$, and every assignment of transfer functions from $F$ to nodes of $G$, the reverse-postorder round-robin iterative algorithm (Algorithm K) computes the exact [meet-over-all-paths solution](../../programming-language-semantics/static-analysis/meet-over-all-paths-versus-the-fixed-point.md) (Theorem 1) and halts in at most $d(G, T) + 3$ passes (including the final halting-detection pass; when $L$ has a top element $1$ and condition $(**)$ holds, Algorithm MK halts in at most $d(G, T) + 2$ passes, Theorem 7, matching Hecht and Ullman's bound for bit-vector problems).
2. **Necessity (Theorem 2, \"only if\" direction).** If $D$ violates condition $(*)$, then there exists a flow-graph instance $(G, T)$ on which Algorithm K requires strictly more than $d(G, T) + 3$ passes (in particular, Kam and Ullman construct instances with $d = 0$ requiring at least $4$ passes, $d = 2$ requiring at least $6$ passes, and instances requiring $2d + 2$ passes in general).

## Proof sketch

In reverse postorder, every non-back edge $(u, v)$ has $\mathrm{rPostorder}(u) < \mathrm{rPostorder}(v)$, so information propagates along any path containing $r$ back edges within $r + 1$ passes. Under rapidity $(*)$, any cycle on a path from $n_0$ to $v$ can be eliminated or traversed at most once without weakening the meet, so every path value is bounded below by the meet over cycle-free paths (which contain at most $d(G, T)$ back edges) plus one pass for single-loop effects and one pass to detect stabilization, yielding $d(G, T) + 3$ passes (and $d(G, T) + 2$ for Algorithm MK). Conversely, a witness $(f, g, x)$ violating $(*)$ allows constructing small flow graphs with $d(G, T) = 0$ (or $d = 2$) where Algorithm K needs strictly more than $d(G, T) + 3$ passes.

## Depends on

- [Monotone frameworks and the work-list algorithm](../../programming-language-semantics/static-analysis/monotone-frameworks-and-the-worklist-algorithm.md)
- [The meet-over-all-paths solution versus the fixed-point solution](../../programming-language-semantics/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)
- [Kleene iteration from the bottom stabilizes on a finite partial order](../../programming-language-semantics/dataflow-analysis-by-kleene-iteration/kildall-stabilizes.md)

## Proof depends on

- [The meet-over-all-paths solution versus the fixed-point solution](../../programming-language-semantics/static-analysis/meet-over-all-paths-versus-the-fixed-point.md)
- [Kleene iteration from the bottom stabilizes on a finite partial order](../../programming-language-semantics/dataflow-analysis-by-kleene-iteration/kildall-stabilizes.md)

## Sources

- J. B. Kam and J. D. Ullman, "Global Data Flow Analysis and Iterative Algorithms", *Journal of the ACM* 23(1):158–171, 1976, [doi:10.1145/321921.321938](https://doi.org/10.1145/321921.321938), Sections 2–5, Theorems 1, 2, and 7.
- M. S. Hecht and J. D. Ullman, "A Simple Algorithm for Global Data Flow Analysis Problems", *SIAM Journal on Computing* 4(4):519–532, 1975, [doi:10.1137/0204044](https://doi.org/10.1137/0204044), Theorem 2.
