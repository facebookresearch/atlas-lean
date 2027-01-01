# Rademacher complexity of linear classes from strongly convex regularizers

If a regularizer is strongly convex with respect to a norm, linear predictors with bounded regularizer have Rademacher complexity at most $XW\sqrt{2/(\sigma n)}$, unifying $\ell_2$, $\ell_1$-type and group-norm margin bounds.

Let $(\mathcal{W}, \|\cdot\|)$ be a closed convex subset of a Banach space with dual norm $\|\cdot\|_*$, and $F : \mathcal{W} \to \mathbb{R}$ a $\sigma$-strongly convex function with respect to $\|\cdot\|$ with $\min F = 0$, $\sigma > 0$. For $W_\star > 0$ let $\mathcal{W}_\star = \{w : F(w) \le W_\star^2\}$, and let $x_1, \dots, x_n$, $n \ge 1$, satisfy $\|x_i\|_* \le X$.

**Theorem (Kakade-Sridharan-Tewari).** The empirical Rademacher complexity of $\{x \mapsto \langle w, x\rangle : w \in \mathcal{W}_\star\}$ satisfies

$$
\mathbb{E}_\varepsilon\sup_{w \in \mathcal{W}_\star}\frac{1}{n}\sum_{i=1}^{n}\varepsilon_i\langle w, x_i\rangle \le XW_\star\sqrt{\frac{2}{\sigma n}} .
$$

Instances: $F(w) = \frac12\|w\|_2^2$ ($\sigma = 1$) makes $\mathcal{W}_\star$ the Euclidean ball of radius $\sqrt2 W_\star$ and gives $\sqrt2 XW_\star/\sqrt n$, i.e. $XB/\sqrt n$ for the ball of radius $B$; $F(w) = \frac12\|w\|_q^2$ with $q \in (1,2]$ ($\sigma = q - 1$) gives $\ell_q/\ell_p$ bounds; on the probability simplex, $F(w) = \sum_j w_j\log w_j + \log d$ (minimum $0$ at the uniform vector, $1$-strongly convex for $\ell_1$, at most $\log d$) with $W_\star^2 = \log d$ gives $X_\infty\sqrt{2\log d/n}$ for $d \ge 2$, and for $d = 1$ the class is a single function of complexity $0$. For i.i.d. inputs with $\|x_i\|_* \le X$ almost surely and integrable losses, contraction bounds the expected uniform one-sided generalization gap of an $L$-Lipschitz loss by a term of order $LXW_\star\sqrt{2/(\sigma n)}$; a bound with high probability needs an additional tail term.

## Expansion

The proof uses Fenchel duality: for $\lambda > 0$, $\sup_{w \in \mathcal{W}_\star} \langle w, \theta \rangle \le (W_\star^2 + F^*(\lambda\theta))/\lambda$, and strong convexity of $F$ gives smoothness of the conjugate, $F^*(\theta + \Delta) \le F^*(\theta) + \langle \nabla F^*(\theta), \Delta \rangle + \frac{1}{2\sigma}\|\Delta\|_*^2$. Applying this to the Rademacher sum and taking expectations telescopes into $\frac{\lambda X^2 n}{2\sigma}$, and optimizing $\lambda$ gives the bound for $X > 0$; for $X = 0$ the complexity is $0$. A good expansion adds pages for strong convexity/strong smoothness duality and the telescoping martingale step.

## Depends on

- [Empirical Rademacher complexity](../../rademacher-complexity/rademacher-complexity.md)
- [Generalization bound for norm-bounded linear predictors with Lipschitz loss](../../generalization-bound-for-norm-bounded-linear-predictors-with.md)

## Proof depends on

- [The contraction lemma](../../rademacher-complexity/rademacher-complexity-coord-map-le.md)
- [Rademacher complexity of l1-bounded linear predictors](../rademacher-complexity-of-l1-bounded-linear-predictors.md)

## Sources

- Sham M. Kakade, Karthik Sridharan, Ambuj Tewari, *On the complexity of linear prediction: risk bounds, margin bounds, and regularization*, Advances in Neural Information Processing Systems 21 (NIPS 2008) (2008), Theorem 1 and Section 3 (Rademacher complexity via strong convexity). [https://proceedings.neurips.cc/paper_files/paper/2008/hash/5b69b9cb83065d403869739ae7f0995e-Abstract.html](https://proceedings.neurips.cc/paper_files/paper/2008/hash/5b69b9cb83065d403869739ae7f0995e-Abstract.html)
