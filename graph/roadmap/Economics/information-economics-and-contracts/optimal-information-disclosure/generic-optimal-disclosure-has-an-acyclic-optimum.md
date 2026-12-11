# Generic optimal disclosure has an acyclic optimum, unique under a nondegeneracy condition

In the setting of [the concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md), let $B^*$ be the set of maximizers of $F$ on $B$ and

$$
\hat B = \{\beta \in B^* : \beta_{ij} = 0 \iff \beta_{ji} = 0 \text{ for all } \{i, j\} \in U\}.
$$

Call $\beta$ *cyclic* if there are distinct prospects $i_1, \dots, i_K$, $K > 2$, with $\beta_{i_k i_{k+1}} > 0$ and $\beta_{i_{k+1} i_k} > 0$ for all $k$, indices taken modulo $K$, and *acyclic* otherwise. Then

1. $\hat B$ is nonempty, convex and compact, and its elements that are acyclic are exactly its extreme points;
2. some $\beta \in \hat B$ is acyclic;
3. if $\sum_{k=1}^K (-1)^k \sqrt{|Z_{i_k i_{k+1}}|} \ne 0$ for every list of distinct prospects $i_1, \dots, i_K$ with $K \ge 4$ even (indices modulo $K$), then $\hat B$ has exactly one element.

## Proof sketch

Write $x_k = (\pi_k, v_k)$ and, for $\{i, j\} \in U$ with $\beta_{ij} + \beta_{ji} > 0$, $\rho_{ij} = \beta_{ij}/(\beta_{ij} + \beta_{ji})$. Since $\partial g/\partial a\,(a, b) = b^2/(a + b)^2$, at a coordinate with $\beta_{ij}, \beta_{ji} > 0$ we have $\partial F/\partial \beta_{ij} = |Z_{ij}|(1 - \rho_{ij})^2$. Along a direction that keeps every ratio $\beta_{ij}/\beta_{ji}$ fixed, $F$ is affine, because $g(a, b) = (a + b)\rho(1 - \rho)$ is linear in $a + b$ for fixed $\rho = a/(a + b)$.

*Nonemptiness, convexity, compactness.* The set $B^*$ is nonempty and convex, since $F$ is continuous and concave on the compact convex $B$. If $\beta \in B^*$ has $\beta_{ij} > 0 = \beta_{ji}$, setting $\beta_{ij} = 0$ keeps $\beta$ in $B$ and does not change $F$, since $g(a, 0) = 0$; doing this for every such pair gives an element of $\hat B$. The pairs $(a, b) \ge 0$ with $a = 0 \iff b = 0$ form a convex set (the origin together with the open quadrant), so $\hat B$ is convex. If $\beta^n \in \hat B$ converge to $\beta^0$, then $\beta^0 \in B^*$ by continuity, and for each pair $\{i, j\}$ pooled by some $\beta^n$, [the fixed ratio of pooling weights](profit-maximizing-pooling-weights-of-a-pair-have-a-fixed-ratio.md) gives a constant $C_{ij} > 0$ with $\beta^n_{ij} = C_{ij}\beta^n_{ji}$ for every $n$, since unpooled terms are $0 = C_{ij} \cdot 0$; passing to the limit, $\beta^0$ satisfies the same equation, so $\beta^0 \in \hat B$, and $\hat B$ is closed and bounded.

*Non-extreme points are cyclic.* If $\beta \in \hat B$ is not extreme, there is $\Delta \ne 0$ with $\beta \pm \Delta \in \hat B$. Then $\Delta_{ij} = 0$ wherever $\beta_{ij} = 0$, and for small $t$ the point $\beta + t\Delta$ pools exactly the pairs that $\beta$ pools, so the fixed ratio gives $\Delta_{ij}/\Delta_{ji} = \beta_{ij}/\beta_{ji} > 0$ on pooled pairs: $\Delta_{ij}$ and $\Delta_{ji}$ are nonzero together and have the same sign. By [generic optimal disclosure](generic-optimal-disclosure-pools-baits-with-switches.md), both rules pool every pooled prospect with probability one, so $\sum_j \Delta_{ij} = 0$ for every $i$. Starting from a pair with $\Delta_{i_1 i_2} \ne 0$, the row sum at $i_2$ gives $i_3 \ne i_1$ with $\Delta_{i_2 i_3}$ of the opposite sign to $\Delta_{i_2 i_1}$, and so on; this walk in the finite graph of pooled pairs never immediately returns, so it closes a cycle of at least three distinct prospects, and $\beta$ is cyclic.

*Cyclic points are not extreme.* Let $\beta \in \hat B$ pool the cycle $1, \dots, K$ (indices modulo $K$), let $\rho_k = \rho_{k, k+1}$ and $A_k = \sqrt{|Z_{k, k+1}|}$. The cycle alternates between baits and switches, so $K$ is even. Prospect $k$ puts positive mass on both pairs $\{k, k+1\}$ and $\{k - 1, k\}$, and moving mass between them keeps $\beta$ in $B$, so the two partial derivatives agree at a maximizer: $(1 - \rho_k) A_k = \rho_{k-1} A_{k-1}$. Multiplying over $k$ gives $\prod_k (1 - \rho_k)/\rho_k = 1$. Put $\varepsilon_1 = \varepsilon$ and $\varepsilon_{k+1} = -\frac{1 - \rho_k}{\rho_k}\varepsilon_k$; going around the cycle returns to $\varepsilon_1$, because $K$ is even. Let $\beta^\pm$ change $\beta_{k, k+1}$ by $\pm\varepsilon_k$ and $\beta_{k, k-1}$ by $\mp\varepsilon_k$ for every $k$. Each prospect's total pooled mass is unchanged, all changed coordinates stay positive for small $\varepsilon$, and

$$
(\beta_{k,k+1} \pm \varepsilon_k)/(\beta_{k+1,k} \mp \varepsilon_{k+1}) = \beta_{k,k+1}/\beta_{k+1,k}.
$$

So $\beta^\pm \in B$, $F$ is affine on the segment from $\beta^-$ to $\beta^+$ with $\beta$ an interior maximizer, hence constant, and $\beta^\pm \in \hat B$ with $\beta = \frac12(\beta^+ + \beta^-)$.

*Items 2 and 3.* A nonempty compact convex set in finite dimension has an extreme point (Mathlib's `IsCompact.extremePoints_nonempty`, `Mathlib/Analysis/Convex/KreinMilman.lean`, line 63 at commit fc4f59e5), which gives item 2. For item 3, with $y_k = \rho_k A_k$ the first-order equations read $y_{k-1} + y_k = A_k$, and since $K$ is even, $\sum_k (-1)^k A_k = \sum_k (-1)^k (y_{k-1} + y_k) = 0$. Under the condition of item 3 no element of $\hat B$ is cyclic, so every element is extreme, and a convex set all of whose points are extreme has at most one point.

## Depends on

- [Generic optimal disclosure solves a concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md)

## Proof depends on

- [Generic optimal disclosure solves a concave program over pooling weights](generic-optimal-disclosure-solves-a-concave-program.md)
- [Generic optimal disclosure pools baits with switches](generic-optimal-disclosure-pools-baits-with-switches.md)
- [Profit-maximizing pooling weights of a pair have a fixed ratio](profit-maximizing-pooling-weights-of-a-pair-have-a-fixed-ratio.md)

## Sources

- L. Rayo and I. Segal, "Optimal information disclosure", *Journal of Political Economy* 118(5) (2010), 949–987, <https://doi.org/10.1086/657922>: Section VI, the restriction (11), Lemma 7, Lemma 8 and Proposition 2, with proofs in the Appendix (Lemma 14 and Corollary 1). This page writes the nondegeneracy condition with square roots of $|Z|$, as in the source's first-order conditions (9). Item 1 combines Lemmas 7 and 8 with the existence of an optimum in Proposition 2; the proofs follow the source's Appendix, with the first-order conditions derived from the partial derivatives of $F$. Read in the authors' manuscript labeled forthcoming in the *Journal of Political Economy*, vol. 118, no. 5 (October 2010).
