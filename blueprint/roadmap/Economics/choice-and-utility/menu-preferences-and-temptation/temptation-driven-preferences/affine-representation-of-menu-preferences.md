# Weak order, continuity and independence give an affine representation of menu preferences

*Setting.* Let $B = \{b_1, \dots, b_K\}$ be a finite set of prizes with $K \ge 2$, and identify $\Delta(B)$ with the probability vectors in $\mathbb R^K$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus) with the Hausdorff metric, and let $\succ$ be a binary relation on $X$ satisfying *weak order* ($\succ$ is asymmetric and negatively transitive), *continuity* (for every menu $x$ the sets $\{x' : x' \succ x\}$ and $\{x' : x \succ x'\}$ are open in the Hausdorff topology) and *independence* (if $x \succ x'$, then $\lambda x + (1-\lambda) z \succ \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$, where

$$\lambda x + (1-\lambda) z = \{\lambda\beta' + (1-\lambda)\beta'' : \beta' \in x, \beta'' \in z\}$$

); $\sim$ is the induced indifference. Let $S_K = \{s \in \mathbb R^K : \sum_k s_k = 0,\ \sum_k s_k^2 = 1\}$ and, for a menu $y$, let $\sigma_y(s) = \max_{\beta \in y} \beta \cdot s$ be its support function on $S_K$.

**Theorem.** There is a function $V : X \to \mathbb R$ such that $x \succ y$ if and only if $V(x) > V(y)$, and $V(\lambda x + (1-\lambda) y) = \lambda V(x) + (1-\lambda) V(y)$ for all menus $x, y$ and all $\lambda \in [0, 1]$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

Dekel, Lipman and Rustichini (2009, Appendix B, p. 961) attribute the result to Dekel, Lipman and Rustichini (2001). Minkowski mixtures of non-convex menus do not satisfy the mixture-space axioms: $\lambda(\mu x + (1-\mu) y) + (1-\lambda) y$ can strictly contain $\lambda\mu x + (1-\lambda\mu) y$ when $y$ is not convex. The intended route is the mixture-space (Herstein–Milnor) theorem on convex menus, together with $x \sim \operatorname{conv}(x)$, which the axioms imply. The mixture-space theorem is due to I. N. Herstein and J. Milnor (1953).

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix B, p. 961 ("DLR show that weak order, continuity and independence imply the existence of a function $V : X \to \mathbb R$ which represents the preference and is affine"). This settles the statement as quoted, not its proof.
