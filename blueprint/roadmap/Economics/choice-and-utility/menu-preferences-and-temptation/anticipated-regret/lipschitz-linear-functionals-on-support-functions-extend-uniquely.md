# A Lipschitz linear functional on support functions extends uniquely to all continuous functions

*Setting.* $Z$ is a finite set with $|Z| \ge 2$,

$$\mathcal U = \{u \in \mathbb R^Z : \sum_z u_z = 0,\ \sum_z u_z^2 = 1\},$$

and $C(\mathcal U)$ is the space of continuous real functions on $\mathcal U$ with the sup norm $\|\cdot\|_\infty$. For a nonempty closed $A \subseteq \Delta(Z)$, $\sigma_A(u) = \max_{p \in A} u \cdot p$ is its [support function](support-functions-of-menus.md);

$$\Sigma = \{\sigma_A : A \subseteq \Delta(Z) \text{ nonempty closed convex}\}.$$

A function $W : \Sigma \to \mathbb R$ is *linear* when

$$W(\lambda \sigma + (1-\lambda) \sigma') = \lambda W(\sigma) + (1-\lambda) W(\sigma')$$

for $\sigma, \sigma' \in \Sigma$, $\lambda \in [0,1]$, and $W(0) = 0$ (here $0 = \sigma_{\{p^*\}}$, $p^*$ the uniform lottery); it is *Lipschitz* when $|W(\sigma) - W(\sigma')| \le \kappa \|\sigma - \sigma'\|_\infty$ for some $\kappa$ and all $\sigma, \sigma' \in \Sigma$.

**Lemma.** Every Lipschitz linear $W : \Sigma \to \mathbb R$ has exactly one continuous linear extension $\bar W : C(\mathcal U) \to \mathbb R$.

## Depends on

- [Support functions of menus](support-functions-of-menus.md)

## Proof depends on

- [Support functions of menus](support-functions-of-menus.md)
- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)

Proof. Let

$$H^* = \{s(\sigma_A - \sigma_B) : s \ge 0,\ A, B \text{ nonempty closed convex}\},$$

a dense linear subspace of $C(\mathcal U)$ by the density page.

- *Well defined on $H^*$.* Put $\hat W(s(\sigma_A - \sigma_B)) = s(W(\sigma_A) - W(\sigma_B))$. If $s(\sigma_A - \sigma_B) = t(\sigma_C - \sigma_D)$ with $s + t > 0$, then

    $$\frac{s}{s+t} \sigma_A + \frac{t}{s+t} \sigma_D = \frac{t}{s+t} \sigma_C + \frac{s}{s+t} \sigma_B,$$

    both sides in $\Sigma$; applying the mixture-linearity of $W$ gives $s W(\sigma_A) + t W(\sigma_D) = t W(\sigma_C) + s W(\sigma_B)$. If $s = t = 0$ both values are $0$.

- *Linear on $H^*$.* Write two elements with a common scale, $f = m(\sigma_A - \sigma_B)$ and $g = m(\sigma_C - \sigma_D)$, as on the density page. Then

    $$f + g = 2m(\sigma_{\frac12 A + \frac12 C} - \sigma_{\frac12 B + \frac12 D}),$$

    and mixture-linearity gives $\hat W(f + g) = \hat W(f) + \hat W(g)$. Also $\hat W(cf) = c \hat W(f)$ for $c \ge 0$ and $\hat W(-f) = m(W(\sigma_B) - W(\sigma_A)) = -\hat W(f)$.

- *Bounded.*

    $$|\hat W(s(\sigma_A - \sigma_B))| = s |W(\sigma_A) - W(\sigma_B)| \le \kappa \|s(\sigma_A - \sigma_B)\|_\infty.$$

- *Extends $W$.* $\sigma_A = 1 \cdot (\sigma_A - \sigma_{\{p^*\}})$, so $\hat W(\sigma_A) = W(\sigma_A) - W(0) = W(\sigma_A)$.
- *Extension.* For $f \in C(\mathcal U)$ choose $f_n \in H^*$ with $f_n \to f$. Then $|\hat W(f_n) - \hat W(f_m)| \le \kappa \|f_n - f_m\|_\infty$, so $\hat W(f_n)$ is Cauchy; its limit $\bar W(f)$ does not depend on the sequence (interleave two sequences). $\bar W$ is linear, satisfies $|\bar W(f)| \le \kappa \|f\|_\infty$ and agrees with $\hat W$ on $H^*$.
- *Uniqueness.* A continuous linear extension $W'$ of $W$ satisfies $W'(s(\sigma_A - \sigma_B)) = s(W(\sigma_A) - W(\sigma_B))$, so it agrees with $\hat W$ on the dense set $H^*$, hence with $\bar W$.

The well-definedness, linearity and boundedness steps are written here; the source cites them to the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemmas 10–11. The source extends by the Hahn–Banach theorem and then uses density for uniqueness; the page writes out the uniform-continuity extension from the dense subspace instead. The same extension and uniqueness step is Mathlib's `LinearMap.extendOfNorm` with `LinearMap.extendOfNorm_eq` and `LinearMap.extendOfNorm_unique` (pinned revision fc4f59e5), with $E = H^*$, $e$ its inclusion into $C(\mathcal U)$ and $C = \kappa$.

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>, Appendix A (pp. 290–291): Lemma 8 ("Any Lipschitz continuous linear functional $W : \Sigma \to \mathbb R$ has a unique continuous linear extension to $C(\mathcal U)$"), the construction of $H$, $H^*$ and $\hat W$, and its outline of the proof in the Supplemental material to Dekel, Lipman, Rustichini and Sarver (2007), Lemma 11. Linearity on $\Sigma$ is read as on the [support-function representation page](support-function-representation-of-menu-preferences.md): mixture-linearity with $W(0) = 0$.
