# The symmetric fiber-value polynomial lies over the base field

**Lemma (Goksel, Corollary 3.2, $Q$-form with $i=2$).** Let $f\in\mathbb F_q[X]$ be monic quadratic over a finite field of odd characteristic, with critical point $\gamma$, and let $g\in\mathbb F_q[X]$ be monic irreducible. Write $f^{\circ j}$ for the $j$-fold composition of $f$. Assume that $g\circ f^{\circ j}$ is separable for every $j\ge 1$, that $g\circ f^{\circ 2}$ is irreducible, and that $g\circ f^{\circ 3}$ is reducible. Choose a monic irreducible $H\in\mathbb F_q[X]$ satisfying $g(f^{\circ 3}(X))=H(X)H(2\gamma-X)$.

Let $R$ be the set of roots of $g\circ f$ in the algebraic closure $\overline{\mathbb F}_q$. For each $\alpha\in R$, let $A_\alpha=\{u_\alpha,v_\alpha\}$ be the two-element set of roots $\beta$ of $H$ with $f^{\circ 2}(\beta)=\alpha$. For any symmetric polynomial $S\in\mathbb F_q[U,V]$, the polynomial

$$ Q^{(2)}_{f,S}(T)=\prod_{\alpha\in R}\bigl(T-S(u_\alpha,v_\alpha)\bigr) $$

has coefficients in $\mathbb F_q$. There is one factor for each fiber, and symmetry makes it independent of the order of the two elements in that fiber.

Frobenius permutes the fibers $A_\alpha$: it preserves the roots of $H$ and commutes with $f^{\circ 2}$, so it sends $A_\alpha$ onto $A_{\alpha^q}$. Since $S$ has coefficients in $\mathbb F_q$, Frobenius therefore permutes the displayed factors and fixes every coefficient of their product.

In the proof of Theorem 1.7, choosing $S(U,V)=U+V$ and substituting $T+2\gamma$ for $T$ gives the polynomial of sums of the two roots in each fiber after each root is centered by subtracting $\gamma$.

## Depends on

- [Frobenius permutes paired fibers of a third-iterate factor](frobenius-paired-fibers-third-iterate.md), for the two elements in each fiber and Frobenius sending each fiber to a fiber.

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178, §3, Corollary 3.2, the polynomial $Q^{(i)}_{f,S}$, p. 171; §4, proof of Theorem 1.7, its use with $i=2$ and $S(x,y)=x+y$, p. 176.
