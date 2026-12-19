# Paired fiber sums descend to the base field

**Lemma (Goksel, Corollary 3.2, pp. 170–171, with $i=1$ and $S(x)=x$).** Let $f\in\mathbb F_q[X]$ be a monic quadratic over a finite field of odd characteristic, with critical point $\gamma$, and let $g\in\mathbb F_q[X]$ be monic and irreducible. Assume that $g(f^{\circ r}(X))$ is separable for every integer $r\ge 1$, where $f^{\circ r}$ denotes $r$-fold composition. Suppose $g(f(X))$ is irreducible and $g(f(f(X)))$ is reducible over $\mathbb F_q$. Choose a monic irreducible $h\in\mathbb F_q[X]$ giving the factorization $g(f(f(X)))=h(X-\gamma)h(\gamma-X)$.

In an algebraic closure of $\mathbb F_q$, write the distinct roots of $g(f(X))$ as $k$ pairs $\{\alpha_j,2\gamma-\alpha_j\}$, indexed by $1\le j\le k$. Let $\beta_j$ and $\omega_j$ be the unique roots of $h(X-\gamma)$ satisfying $f(\beta_j)=\alpha_j$ and $f(\omega_j)=2\gamma-\alpha_j$, respectively. Then the polynomial in the indeterminate $T$ formed from these sums has coefficients in the base field:

$$\prod_{j=1}^{k}\bigl(T-(\beta_j+\omega_j)\bigr)\in\mathbb F_q[T].$$

## Depends on

- [Reflected factors at the second quadratic iterate](reflected-factors-at-second-quadratic-iterate.md)

## Proof depends on

- [Polynomial evaluation commutes with the Frobenius power](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178, §3, Lemma 3.1(b)–(c), pp. 169–170, and Corollary 3.2, pp. 170–171; the singleton fibers are displayed in §4, equations (4.2)–(4.3), p. 172.
