# Characterization of finite additive expected-utility representations of menu preferences

*Setting.* Let $B$ be a finite nonempty set of prizes and $\Delta(B)$ the set of lotteries on $B$, viewed as a subset of $\mathbb R^B$. Let $X$ be the set of closed nonempty subsets of $\Delta(B)$ (menus), with the Hausdorff metric. Let $\succ$ be a binary relation on $X$, and write $x \sim y$ when neither $x \succ y$ nor $y \succ x$. For menus $x, y$ and $\lambda \in [0,1]$ put

$$\lambda x + (1-\lambda) y = \{\lambda \beta' + (1-\lambda)\beta'' : \beta' \in x,\ \beta'' \in y\},$$

and write $\operatorname{conv}(x)$ for the convex hull of $x$.

A function $U : \Delta(B) \to \mathbb R$ is an *expected-utility function* if $U(\beta) = \sum_{b \in B} \beta(b)\, U(b)$ for every $\beta$, where $U(b)$ is the value at the degenerate lottery on $b$. A *finite additive EU representation* of $\succ$ is a pair of finite families of expected-utility functions $w_1, \dots, w_I$ and $v_1, \dots, v_J$ such that, with

$$V(x) = \sum_{i=1}^{I} \max_{\beta \in x} w_i(\beta) - \sum_{j=1}^{J} \max_{\beta \in x} v_j(\beta),$$

$x \succ y$ holds if and only if $V(x) > V(y)$.

The axioms are:

- *Weak order:* $\succ$ is asymmetric and negatively transitive.
- *Continuity:* for every menu $x$ the sets $\{x' \in X : x' \succ x\}$ and $\{x' \in X : x \succ x'\}$ are open in the Hausdorff topology.
- *Independence:* if $x \succ x'$, then $\lambda x + (1-\lambda) z \succ \lambda x' + (1-\lambda) z$ for every $\lambda \in (0,1]$ and every menu $z$.
- *Finiteness:* every menu $x$ has a finite critical subset, where $x' \subseteq \operatorname{conv}(x)$ is *critical* for $x$ if $y \sim x$ for every menu $y$ with $x' \subseteq \operatorname{conv}(y) \subseteq \operatorname{conv}(x)$.

**Theorem.** $\succ$ has a finite additive EU representation if and only if it satisfies weak order, continuity, independence and finiteness.

## Depends on

None beyond the definitions on this page.

## Proof depends on

- [Weak order, continuity and independence give an affine representation of menu preferences](affine-representation-of-menu-preferences.md)
- [Menus with equal support on the tangent directions are indifferent](equal-support-on-tangent-directions-gives-indifference.md)

The final step: the affine $V$ induces a well-defined affine $W$ on the convex set $\{(\sigma_y(s))_{s \in S^*} : y \in X\} \subseteq \mathbb R^{S^*}$, which contains $0$. The source extends $W$ to a linear functional, citing Aliprantis and Border, Lemma 6.13. A linear extension needs $W(0) = 0$, that is, $V$ normalized to vanish at the menu whose support function is $0$. The extension used is that an affine function on a convex subset of $\mathbb R^{S^*}$ containing $0$ and vanishing there extends to a linear functional on $\mathbb R^{S^*}$. For necessity, the maximizers of the finitely many states over $\operatorname{conv}(x)$ form a finite critical set, and continuity and independence follow because maximizing a linear function is Hausdorff-continuous and additive over Minkowski mixtures. The construction above assumes $|B| \ge 2$. For $|B| = 1$ there is a single menu, and the empty families ($I = J = 0$) represent the preference.

## Sources

- E. Dekel, B. L. Lipman and A. Rustichini, "Temptation-driven preferences", *Review of Economic Studies* 76 (2009), 937–971, <https://doi.org/10.1111/j.1467-937X.2009.00560.x>, Section 2 (prizes, lotteries, menus, expected-utility functions, Definition 1) and Appendix B (Definition 6, Axioms 8–11, Definition 7, Theorem 6). The source takes its strict relation $\succ$ as the primitive in Axiom 8 and calls the theorem's representation the finite additive EU representation of Definition 1 (Definition 6 is the equivalent state-space form).
