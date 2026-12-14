# Fomin–Grandoni–Kratsch measure and conquer

Fomin, Grandoni and Kratsch introduced measure and conquer, analysing branching algorithms with a weighted measure of the instance; it shows that minimum dominating set is solvable in $O^{\ast}(2^{0.610n})$ time and polynomial space and maximum independent set by a simple algorithm in $O^{\ast}(2^{0.287n})$ time.

**Theorem (Fomin, Grandoni and Kratsch, 2009).** Write $O^{\ast}(g(n))$ for $O(g(n) \cdot p(n))$ for some polynomial $p$. For a finite simple undirected graph $G$ with $n$ vertices:

(1) a minimum dominating set of $G$ (a smallest set $D$ of vertices such that every vertex is in $D$ or adjacent to a vertex of $D$) can be computed by a deterministic algorithm in time $O^{\ast}(2^{0.610n})$ and polynomial space, and in time $O^{\ast}(2^{0.598n})$ using exponential space;

(2) a maximum independent set of $G$ can be computed by a deterministic algorithm in time $O^{\ast}(2^{0.287n})$ and polynomial space.

Since $2^{0.598} < 1.5136 < 1.5137$ and $2^{0.287} < 1.2201 < 1.2202$, the polynomial factors are absorbed by the strictly larger bases, and the bounds in (1) and (2) imply the bare bounds $O(1.5137^{n})$ and $O(1.2202^{n})$ reported in the source. The dominating set bounds come from an algorithm for minimum set cover with universe $U$ and family $\mathcal{S}$ running in time $O^{\ast}(2^{0.305(|U| + |\mathcal{S}|)})$ in polynomial space and $O^{\ast}(2^{0.299(|U| + |\mathcal{S}|)})$ in exponential space, applied with $|U| = |\mathcal{S}| = n$.

## Expansion

Minimum dominating set is reformulated as minimum set cover with universe $V$ and the closed neighbourhoods as sets. The set cover algorithm branches on a largest set (include it or discard it), removes sets contained in other sets, takes sets forced by elements of frequency one, and solves instances with all sets of size two by a polynomial-time matching algorithm. Instead of measuring an instance by $|U| + |\mathcal{S}|$, measure and conquer assigns weights $w(i)$ to elements of frequency $i$ and $v(j)$ to sets of size $j$, chosen by numerical optimization, and bounds the number of subproblems by solving the resulting system of branching recurrences, which yields the exponent $0.305$; memoization of solutions to small subproblems trades space for the improved exponent $0.299$. For independent set, a simple algorithm branches on a vertex of maximum degree (with folding of degree-two vertices and a mirror-vertex rule), and a measure giving vertices of degree $d$ a weight depending on $d$ leads to the bound $O^{\ast}(2^{0.287n})$ after a refined case analysis. The measures are nonnegative and at most $n$ (or $|U| + |\mathcal{S}|$), so a bound in terms of the measure converts into the stated bounds.

A formalization needs the set cover formulation of dominating set, the reduction rules and branching rules with their correctness, the weighted measure, the branching-recurrence bound for systems of recurrences, and the polynomial-time case of sets of size two.

Key unstated prerequisites needed before this node is ready for formalization:

- Reduction of minimum dominating set to minimum set cover with $|U| = |\mathcal{S}| = n$ using closed neighbourhoods.
- Branching-recurrence bound: if every branching vector, measured in a nonnegative measure $\mu \le \mu_{\max}$, has branching factor at most $\lambda$, the algorithm makes $O^{\ast}(\lambda^{\mu_{\max}})$ recursive calls.
- Polynomial-time solvability of set cover instances in which every set has size at most two, via maximum matching.
- Correctness of the independent set rules: branching on a maximum-degree vertex, degree-two folding, and the mirror rule (if $v$ is not chosen then its mirrors are not chosen either).

## Depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)

## Proof depends on

- [Dominating set](../../../../GraphTheory/independence-and-domination/dominating-sets/is-dominating.md)
- [Branching vectors and branching factors](../branching-vectors-and-factors.md)
- [Branching-vector bound for search-tree recurrences](../branching-recurrence-bound.md)

## Sources

- F. V. Fomin, F. Grandoni and D. Kratsch, "A measure & conquer approach for the analysis of exact algorithms", Journal of the ACM 56(5) (2009), Article 25, 1–32, [https://doi.org/10.1145/1552285.1552286](https://doi.org/10.1145/1552285.1552286) (main theorems for minimum set cover, minimum dominating set and maximum independent set, stated in Section 1 with the measure-and-conquer analyses in the subsequent sections).
