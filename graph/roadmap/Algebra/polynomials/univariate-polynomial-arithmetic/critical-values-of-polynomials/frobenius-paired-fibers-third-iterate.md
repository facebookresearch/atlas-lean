# Frobenius permutes paired fibers of a third-iterate factor

**Lemma (Goksel, Lemma 3.1(b)–(c), with $i=2$).** Let $f\in\mathbb F_q[X]$ be monic quadratic over a finite field of odd characteristic, with critical point $\gamma$. Let $g\in\mathbb F_q[X]$ be monic irreducible, and write $f^{\circ j}$ for the $j$-fold composition of $f$. Assume that $g\circ f^{\circ j}$ is separable for every $j\ge 1$, that $g\circ f^{\circ 2}$ is irreducible, and that $g\circ f^{\circ 3}$ is reducible. Choose a monic irreducible $H\in\mathbb F_q[X]$ satisfying $g(f^{\circ 3}(X))=H(X)H(2\gamma-X)$.

For each root $\alpha$ of $g\circ f$ in the algebraic closure $\overline{\mathbb F}_q$, let $\alpha^*=2\gamma-\alpha$ be its distinct reflected root and set

$$ A_\alpha=\{\beta\in\overline{\mathbb F}_q:H(\beta)=0,\ f^{\circ 2}(\beta)=\alpha\}. $$

Each $A_\alpha$ has two elements. Writing $\Phi(A)=\{\beta^q:\beta\in A\}$ for the action of Frobenius on a set of roots, the action takes each unordered pair of fibers to the pair indexed by the Frobenius images of its two roots:

$$ \{\Phi(A_\alpha),\Phi(A_{\alpha^*})\}=\{A_{\alpha^q},A_{(\alpha^*)^q}\}. $$

## Depends on

- [The Galois field with pⁿ elements](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Irreducible elements in a monoid](../../../divisibility-and-gcd/irreducible-elements.md)
- [Polynomial evaluation commutes with the Frobenius power](../../../../FieldTheory/finite-fields/polynomials-over-finite-fields/aeval-pow-card-eq-pow-card.md)

## Sources

- Vefa Goksel, [*A note on the factorization of iterated quadratics over finite fields*](https://doi.org/10.5802/jtnb.1358), *Journal de Théorie des Nombres de Bordeaux* **38** (2026), no. 1, 163–178, §3, Lemma 3.1(a) for the reflected factorization and Lemma 3.1(b)–(c) for the fiber sizes and action, pp. 169–170.
