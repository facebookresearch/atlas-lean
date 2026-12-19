# Equivalent conditions on production

Let $Y_1, \dots, Y_J$ be the production sets of a [production economy](production-economy-and-walrasian-equilibrium.md), each a nonempty closed convex subset of $\mathbb{R}^K$. For a price vector $p \in \mathbb{R}^K$ let

$$Y_j(p) = \operatorname{argmax}\{p \cdot y_j : y_j \in Y_j\},$$

which may be empty. Let $Y = Y_1 + \dots + Y_J$ be the total production set, which is convex but need not be closed. For a nonempty convex set $C \subseteq \mathbb{R}^K$ let

$$C^\infty = \{w \in \mathbb{R}^K : c + \tau w \in C \text{ for all } c \in C \text{ and } \tau > 0\}$$

be its recession cone. For vectors, $p > 0$ means that every coordinate of $p$ is positive.

**Theorem.** The following conditions are equivalent:

1. there is a price vector $\hat p > 0$ such that $Y_j(\hat p)$ is nonempty and bounded for every $j$;
2. the set of $p \ge 0$ such that $Y_j(p)$ is nonempty for every $j$ has nonempty interior;
3. the set of $p \ge 0$ such that $\sup\{p \cdot y_j : y_j \in Y_j\} < \infty$ for every $j$ has nonempty interior;
4. $Y$ is closed, $Y^\infty \cap (-Y^\infty) = \{0\}$ and $Y^\infty \cap \mathbb{R}^K_+ = \{0\}$.

## Depends on

- [Production economy and Walrasian equilibrium](production-economy-and-walrasian-equilibrium.md)

## Proof depends on

- [Fenchel conjugate](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/fenchel-moreau-theorem/fenchel-conj.md)
- [Subdifferential of a convex function](../../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/subdifferential-calculus/convex-subdifferential.md)
- [Negative polar cone](../../../../Analysis/convex-analysis-and-variations/projections-regularization-and-variational-inequalities/moreau-decomposition/polar-cone.md)

## Proof sketch

A proof must:

- take the support function $S_j(p) = \sup\{p \cdot y_j : y_j \in Y_j\}$, the Fenchel conjugate of the indicator of $Y_j$, and show that it is a proper lower semicontinuous positively homogeneous convex function whose effective domain $\operatorname{dom} S_j$ is a convex cone with closure the negative polar cone of $Y_j^\infty$;
- show that the subdifferential $\partial S_j(p)$ is $Y_j(p)$, and use that a proper convex function on $\mathbb{R}^K$ has nonempty subgradient sets on the relative interior of its domain and nonempty bounded ones exactly at the interior points of its domain;
- deduce that conditions 1, 2 and 3 each say that some $\hat p$ lies in $\operatorname{int} \mathbb{R}^K_+$ and in $\operatorname{int}(\operatorname{dom} S_j)$ for every $j$, the interior of a finite intersection being the intersection of the interiors;
- show that a common interior point of the $\operatorname{dom} S_j$ makes $Y$ closed, by applying Rockafellar's Theorem 16.5 to the $S_j$, whose conjugates are the indicators of the $Y_j$, as the source does;
- for closed $Y$, use that $S = S_1 + \dots + S_J$ is the support function of $Y$, so that $\operatorname{dom} S = \bigcap_j \operatorname{dom} S_j$ has closure the negative polar cone of $Y^\infty$;
- show that $\operatorname{dom} S$ has nonempty interior exactly when $Y^\infty \cap (-Y^\infty) = \{0\}$, and that, given this, its interior meets $\operatorname{int} \mathbb{R}^K_+$ exactly when $Y^\infty \cap \mathbb{R}^K_+ = \{0\}$, which gives the equivalence with condition 4 in both directions.

## Sources

- A. Jofré, R. T. Rockafellar and R. J-B. Wets, "Variational inequalities and economic equilibrium", *Mathematics of Operations Research* 32(1):32–50, 2007, <https://doi.org/10.1287/moor.1060.0233>: Section 4, Assumption (A5), the recession cones (4.6), the total production set (4.7), Proposition 3 with conditions (A5′), (A5′′) and (A5′′′), and its proof through (4.8). The convex analysis facts in the proof are cited there from R. T. Rockafellar, *Convex Analysis*, Princeton University Press, 1970, Sections 8, 13 and 23 and Theorem 16.5. Locators are to the published article, read from the copy on the second author's university page, pages 40–41.
