# Equal support on the tangent directions gives indifference to the polytope

*Setting.* Let $B = \{b_1, \dots, b_K\}$ be a finite set of prizes with $K \ge 2$, and identify $\Delta(B)$ with the probability vectors in $\mathbb R^K$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus) with the Hausdorff metric, and let $\succ$ be a binary relation on $X$ satisfying *weak order* ($\succ$ is asymmetric and negatively transitive), *continuity* (for every menu $x$ the sets $\{x' : x' \succ x\}$ and $\{x' : x \succ x'\}$ are open in the Hausdorff topology) and *independence* (if $x \succ x'$, then $\lambda x + (1-\lambda) z \succ \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$, where

$$\lambda x + (1-\lambda) z = \{\lambda\beta' + (1-\lambda)\beta'' : \beta' \in x, \beta'' \in z\}$$

); $\sim$ is the induced indifference. Let $S_K = \{s \in \mathbb R^K : \sum_k s_k = 0,\ \sum_k s_k^2 = 1\}$ and, for a menu $y$, let $\sigma_y(s) = \max_{\beta \in y} \beta \cdot s$ be its support function on $S_K$. A set $x' \subseteq \operatorname{conv}(z)$ is *critical* for a menu $z$ if $y \sim z$ for every menu $y$ with $x' \subseteq \operatorname{conv}(y) \subseteq \operatorname{conv}(z)$.

*Construction.* Let $x^*$ be a sphere in the interior of $\Delta(B)$: a set $\{\beta \in \Delta(B) : \|\beta - c\| \le \rho\}$ with $\rho > 0$ and centre $c$, contained in the relative interior of $\Delta(B)$. For $\beta$ on its relative boundary let $g(\beta) \in S_K$ be the unique $s$ such that $\beta$ is the unique maximizer of $\alpha \cdot s$ over $\alpha \in x^*$. Let $x_c$ be a finite subset of the relative boundary of $x^*$ that is critical for $x^*$, put $S^* = g(x_c)$, and let

$$x = \bigcap_{\beta \in x_c} \{\alpha \in \Delta(B) : \alpha \cdot g(\beta) \le \beta \cdot g(\beta)\},$$

the polytope cut out by the hyperplanes tangent to $x^*$ at the points of $x_c$.

**Lemma.** If $y$ is a menu with $\sigma_y(s) = \sigma_x(s)$ for every $s \in S^*$, then $y \sim x$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [The tangent polytope inherits the finite critical subset](tangent-polytope-has-the-critical-subset.md)

The source's argument has three steps.

- Replacing $y$ by its convex hull does not change the support function. Then $y \subseteq x$, because $x = \bigcap_{s \in S^*} \{\gamma : \gamma \cdot s \le \sigma_x(s)\}$.
- For $\lambda$ close to $1$, $x_c \subseteq \lambda x + (1-\lambda) y \subseteq x$: each point of $x_c$ lies in the relative interior of a face of $x$ that $y$ meets.
- Criticality and independence give $y \sim x$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix B, p. 960, Lemma 4 and its proof. The source states the lemma for "any set" $y$; the page restricts to menus, the domain of $\succ$.
