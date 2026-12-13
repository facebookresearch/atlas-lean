# Matoušek–Welzl–Wernisch discrepancy for bounded dual shatter functions

If any m ranges of a set system on n points partition the points into O(m^d) classes, the system can be 2-coloured with discrepancy n to the power 1/2 − 1/(2d) times the square root of log n, deterministically in polynomial time, and it has (1/r)-approximations of size about r to the power 2 − 2/(d+1).

**Theorem (Matoušek, Welzl and Wernisch, 1993).** For a finite set $X$ and a family $\mathcal{S}$ of subsets of $X$, write $\chi(S) = \sum_{x \in S} \chi(x)$ for $\chi : X \to \{-1, +1\}$; the *discrepancy* is $\mathrm{disc}(\mathcal{S}) = \min_{\chi} \max_{S \in \mathcal{S}} |\chi(S)|$, with the maximum over an empty family taken to be $0$. The *dual shatter function* $\pi^*_{\mathcal{S}}(m)$ is the maximum, over subfamilies $\mathcal{A} \subseteq \mathcal{S}$ with $|\mathcal{A}| \le m$, of the number of classes of the equivalence relation on $X$ in which $x \sim y$ iff $x$ and $y$ lie in exactly the same members of $\mathcal{A}$. A subset $A \subseteq X$ is a *$(1/r)$-approximation* if $\bigl| |S \cap A|/|A| - |S|/|X| \bigr| \le 1/r$ for every $S \in \mathcal{S}$. Let $d \ge 1$ be an integer and $C \ge 1$. There are constants depending only on $d$ and $C$ such that for every finite $X$ with $|X| = n \ge 2$ and every family $\mathcal{S}$ with $\pi^*_{\mathcal{S}}(m) \le C m^d$ for all $m \ge 1$:

(i) $\mathrm{disc}(\mathcal{S}) = O\bigl(n^{\frac12 - \frac{1}{2d}} \sqrt{\log n}\bigr)$ if $d \ge 2$, and $\mathrm{disc}(\mathcal{S}) = O(\log n)$ if $d = 1$;

(ii) for every real $r \ge 2$ there is a nonempty $(1/r)$-approximation $A \subseteq X$ with $|A| \le \min\bigl(n,\, O(r^{2 - \frac{2}{d+1}} (\log r)^{\frac{d}{d+1}})\bigr)$ if $d \ge 2$, and $|A| \le \min(n, O(r \log r))$ if $d = 1$;

(iii) when $\mathcal{S}$ is given explicitly by its incidence lists, a colouring and an approximation with these bounds can be computed by a deterministic algorithm in time polynomial in $n + |\mathcal{S}|$.

This is the dual counterpart of the primal-shatter-function theorem of the same paper, whose logarithmic factor Matoušek later removed (the theorem on Matoušek's tight bound for halfspaces). Neither hypothesis implies the other with the same exponent: for intersections of $n$ points in $\mathbb{R}^d$ with balls the dual shatter function is $O(m^d)$ while the primal one is of order $m^{d+1}$, so (i) gives $n^{1/2 - 1/(2d)}\sqrt{\log n}$ where the primal bound gives only $n^{1/2 - 1/(2(d+1))}$.

## Expansion

Discrepancy via matchings with low crossing number. Say that a set $S$ *crosses* a pair $\{x, y\}$ if it contains exactly one of $x, y$. The paper constructs a matching $M$ of all points of $X$ but at most one such that every $S \in \mathcal{S}$ crosses $O(n^{1 - 1/d})$ edges of $M$ for $d \ge 2$, and $O(\log n)$ edges for $d = 1$, by the iterative reweighting method: the dual shatter bound guarantees that, for any nonnegative weights on the ranges, some pair of the not yet matched points is crossed by ranges of small total weight, and doubling the weights of the ranges crossing each chosen edge bounds the final crossing number by the logarithm of the total weight. Colour each edge of $M$ by $+1, -1$ in a random order and the unmatched point arbitrarily. For each $S$ the edges inside $S$ or outside $S$ contribute $0$, so $\chi(S)$ is a sum of at most $\kappa$ independent $\pm 1$ terms plus at most $1$, where $\kappa$ is the crossing number; by Chernoff's bound and a union bound over the distinct sets $S \in \mathcal{S}$, of which there are polynomially many in $n$ (a dual shatter bound $O(m^d)$ bounds the VC-dimension and hence, by the Sauer–Shelah lemma, the number of distinct ranges), some colouring has $|\chi(S)| = O(\sqrt{\kappa \log n})$ for all $S$, which is (i). The method of conditional probabilities derandomizes the colouring, and the reweighting is deterministic, which gives (iii).

Approximations by halving. Adding $X$ itself as a range leaves the dual shatter function unchanged, since $X$ refines no partition. Start with $A_0 = X$; given $A_j$ with $a$ points (discarding one point if $a$ is odd, changing every ratio by at most $1/a$), colour $A_j$ with discrepancy $\Delta(a)$ for all traces and for $A_j$ itself, and keep the points coloured $+1$. Each ratio changes by $O(\Delta(a)/a)$ per step, these errors decrease geometrically along the halving, and stopping at the last size $s$ with $\Delta(s)/s \le c/r$ gives (ii): for $d \ge 2$, $s^{1/2 + 1/(2d)} \approx r \sqrt{\log r}$, that is $s = O(r^{2d/(d+1)} (\log r)^{d/(d+1)})$ with $2d/(d+1) = 2 - 2/(d+1)$.

Key unstated prerequisites needed before this node is ready for formalization:

- Dual shatter functions and their relation to primal shatter functions and VC-dimension
- Spanning paths and matchings with low crossing number via iterative reweighting
- Chernoff bounds, the method of conditional probabilities, and the halving method turning discrepancy bounds into approximations

## Depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Matoušek's tight upper bound for halfspace discrepancy](matousek-tight-halfspace-discrepancy.md)

## Proof depends on

- [Discrepancy of a real matrix](../../../../Combinatorics/discrepancy-theory/koml-s-conjecture/discrepancy.md)
- [Sauer-Shelah bound on traces](../../../machine-learning/pac-learning/sample-complexity-and-combinatorial-dimensions/finite-traces-of-a-concept-class/card-trace-family-le-sum-vc-dim.md)
- [Chazelle–Welzl spanning trees with low crossing number](../cuttings-and-simplex-range-searching/chazelle-welzl-spanning-trees-low-crossing.md)
- [ε-sample theorem](../epsilon-sample-theorem.md)

## Sources

- J. Matoušek, E. Welzl and L. Wernisch, "Discrepancy and approximations for bounded VC-dimension", *Combinatorica* 13(4) (1993), 455–466, [https://doi.org/10.1007/bf01303517](https://doi.org/10.1007/bf01303517) (the main theorem for dual shatter functions: discrepancy, approximations and their deterministic polynomial-time computation).
- J. Matoušek, E. Welzl and L. Wernisch, "Discrepancy and approximations for bounded VC-dimension", technical report B-91-06, Freie Universität Berlin, 1991, [https://refubium.fu-berlin.de/handle/fub188/17772](https://refubium.fu-berlin.de/handle/fub188/17772) (abstract; Section 1, the two main theorems for primal and dual shatter functions; Section 2, the lemmas turning discrepancy bounds into approximations).
