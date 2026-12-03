# The tangent polytope inherits the finite critical subset

*Setting.* Let $B = \{b_1, \dots, b_K\}$ be a finite set of prizes with $K \ge 2$, and identify $\Delta(B)$ with the probability vectors in $\mathbb R^K$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus) with the Hausdorff metric, and let $\succ$ be a binary relation on $X$ satisfying *weak order* ($\succ$ is asymmetric and negatively transitive), *continuity* (for every menu $x$ the sets $\{x' : x' \succ x\}$ and $\{x' : x \succ x'\}$ are open in the Hausdorff topology) and *independence* (if $x \succ x'$, then $\lambda x + (1-\lambda) z \succ \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$, where

$$\lambda x + (1-\lambda) z = \{\lambda\beta' + (1-\lambda)\beta'' : \beta' \in x, \beta'' \in z\}$$

); $\sim$ is the induced indifference. Let $S_K = \{s \in \mathbb R^K : \sum_k s_k = 0,\ \sum_k s_k^2 = 1\}$ and, for a menu $y$, let $\sigma_y(s) = \max_{\beta \in y} \beta \cdot s$ be its support function on $S_K$.

*Construction.* Let $x^*$ be a sphere in the interior of $\Delta(B)$: a set $\{\beta \in \Delta(B) : \|\beta - c\| \le \rho\}$ with $\rho > 0$ and centre $c$, contained in the relative interior of $\Delta(B)$. For $\beta$ on its relative boundary let $g(\beta) \in S_K$ be the unique $s$ such that $\beta$ is the unique maximizer of $\alpha \cdot s$ over $\alpha \in x^*$. Let $x_c$ be a finite subset of the relative boundary of $x^*$ that is critical for $x^*$, put $S^* = g(x_c)$, and let

$$x = \bigcap_{\beta \in x_c} \{\alpha \in \Delta(B) : \alpha \cdot g(\beta) \le \beta \cdot g(\beta)\},$$

the polytope cut out by the hyperplanes tangent to $x^*$ at the points of $x_c$.

A set $x' \subseteq \operatorname{conv}(z)$ is *critical* for a menu $z$ if $y \sim z$ for every menu $y$ with $x' \subseteq \operatorname{conv}(y) \subseteq \operatorname{conv}(z)$.

**Lemma.** $x_c$ is critical for $x$, and $x \sim x^*$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [A polytope is the convex hull of its finitely many extreme points](../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/polytope-is-convex-hull-of-its-extreme-points.md)
- [The convex hull of a Minkowski sum is the sum of the convex hulls](../../../../Analysis/convex-analysis-and-variations/convex-hulls-of-finite-sets/convex-hull-of-minkowski-sum.md)

- For a convex $y$ with $x_c \subseteq y \subseteq x$ and $\varepsilon > 0$, let $y_\varepsilon$ be the convex hull of $x_c$ together with the points of $y$ at least $\varepsilon$ below every tangent hyperplane.
- The source's Claim 1 gives $\lambda < 1$ with

    $$\lambda \operatorname{conv}(x_c) + (1-\lambda) y_\varepsilon \subseteq x^*,$$

    first reducing to $y = x$.

- Write $x_\varepsilon = \operatorname{conv}(E)$ with $E$ finite. Then

    $$\lambda \operatorname{conv}(x_c) + (1-\lambda) x_\varepsilon = \operatorname{conv}(\lambda x_c + (1-\lambda) E)$$

    (Minkowski sums of hulls). So it suffices that the finitely many points $\lambda\alpha_1 + (1-\lambda)\alpha_2$ lie in the convex set $x^*$. The source checks this with a compactness argument on $S_K$.

- That $x_\varepsilon$ is the convex hull of a finite set: it is the convex hull of $x_c$ and the bounded polyhedron

    $$\{\alpha \in x : \alpha \cdot g(\beta) \le \beta \cdot g(\beta) - \varepsilon\ \forall \beta \in x_c\}.$$

    This uses that a bounded polyhedron is the convex hull of its finitely many vertices (the Minkowski–Weyl theorem).

- Criticality of $x_c$ for $x^*$, independence and continuity as $\varepsilon \downarrow 0$ then give $y \sim x^* \sim x$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix B, pp. 958–960: the construction of $S_K$, $\sigma$, $x^*$, $x_c$, $g$ and $S^*$; equation (B1); Lemma 3 with Claim 1 and their proofs. The source says $x_c \subset x$ and that $x_c$ may be taken on the boundary of $x^*$ (p. 958); the page assumes the latter.
    - The page takes $x^*$, the source's "sphere in the interior of $\Delta(B)$", to be a closed Euclidean ball of radius $\rho > 0$ relative to the affine hull of $\Delta(B)$.
