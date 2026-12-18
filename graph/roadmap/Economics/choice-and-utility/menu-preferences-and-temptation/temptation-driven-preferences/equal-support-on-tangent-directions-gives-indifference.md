# Menus with equal support on the tangent directions are indifferent

*Setting.* Let $B = \{b_1, \dots, b_K\}$ be a finite set of prizes with $K \ge 2$, and identify $\Delta(B)$ with the probability vectors in $\mathbb R^K$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus) with the Hausdorff metric, and let $\succ$ be a binary relation on $X$ satisfying *weak order* ($\succ$ is asymmetric and negatively transitive), *continuity* (for every menu $x$ the sets $\{x' : x' \succ x\}$ and $\{x' : x \succ x'\}$ are open in the Hausdorff topology) and *independence* (if $x \succ x'$, then $\lambda x + (1-\lambda) z \succ \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$, where

$$\lambda x + (1-\lambda) z = \{\lambda\beta' + (1-\lambda)\beta'' : \beta' \in x, \beta'' \in z\}$$

); $\sim$ is the induced indifference. Let $S_K = \{s \in \mathbb R^K : \sum_k s_k = 0,\ \sum_k s_k^2 = 1\}$ and, for a menu $y$, let $\sigma_y(s) = \max_{\beta \in y} \beta \cdot s$ be its support function on $S_K$.

*Construction.* Let $x^*$ be a sphere in the interior of $\Delta(B)$: a set $\{\beta \in \Delta(B) : \|\beta - c\| \le \rho\}$ with $\rho > 0$ and centre $c$, contained in the relative interior of $\Delta(B)$. For $\beta$ on its relative boundary let $g(\beta) \in S_K$ be the unique $s$ such that $\beta$ is the unique maximizer of $\alpha \cdot s$ over $\alpha \in x^*$. Let $x_c$ be a finite subset of the relative boundary of $x^*$ that is critical for $x^*$ (a set $x_0 \subseteq \operatorname{conv}(x^*)$ is *critical* for $x^*$ if every menu $y$ with $x_0 \subseteq \operatorname{conv}(y) \subseteq \operatorname{conv}(x^*)$ satisfies $y \sim x^*$), put $S^* = g(x_c)$, and let

$$x = \bigcap_{\beta \in x_c} \{\alpha \in \Delta(B) : \alpha \cdot g(\beta) \le \beta \cdot g(\beta)\},$$

the polytope cut out by the hyperplanes tangent to $x^*$ at the points of $x_c$.

**Lemma.** If $y$ and $\hat y$ are menus with $\sigma_y(s) = \sigma_{\hat y}(s)$ for every $s \in S^*$, then $y \sim \hat y$.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Equal support on the tangent directions gives indifference to the polytope](equal-support-on-tangent-directions-gives-indifference-to-the-polytope.md)

The source's argument:

- For $\lambda \in (0,1)$, let $u_\lambda = (\sigma_x - \lambda \sigma_y)/(1-\lambda)$ on $S^*$ and

    $$z_\lambda = \{\beta \in \Delta(B) : \beta \cdot s \le u_\lambda(s)\ \forall s \in S^*\}.$$

- For some $\lambda$, every constraint of $z_\lambda$ is attained. This holds because $u_\lambda \to \sigma_x$ as $\lambda \downarrow 0$ and $S^*$ is finite.
- Then $\sigma_{\lambda y + (1-\lambda) z_\lambda} = \sigma_x$ on $S^*$. The same holds with $\hat y$ in place of $y$.
- The previous lemma and independence give $y \sim \hat y$.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Appendix B, pp. 960–961, Lemma 5 and its proof.
