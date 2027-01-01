# Arithmetic genus criterion for finite dynatomic exceptional sets

**Lemma 2.1 (Krumm).** Let $n\geq 1$ be an integer, let $t$ be an indeterminate, and set $\phi(X)=X^2+t$. Write $\phi^{\circ d}$ for the $d$-fold iterate and $\mu$ for the Möbius function. Form the polynomial

$$
\Phi_n(t,X)=\prod_{d\mid n}\bigl(\phi^{\circ d}(X)-X\bigr)^{\mu(n/d)}.
$$

Let $S$ be its splitting field over $\mathbb Q(t)$ and let $G=\operatorname{Gal}(S/\mathbb Q(t))$. For $c\in\mathbb Q$, let $G_c$ be the Galois group over $\mathbb Q$ of the polynomial obtained by evaluating the coefficients of $\Phi_n(t,X)$ at $t=c$. Choose one representative $M_i$ of each conjugacy class of maximal proper subgroups of $G$. If every fixed field $S^{M_i}$ has genus greater than one, then $\{c\in\mathbb Q:G_c\not\cong G\}$ is finite.

## Depends on

- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Proof depends on

- Write $C_i$ for the smooth projective quotient curve with function field $S^{M_i}$ and $\pi_i:C_i\to\mathbb P^1$ for the map induced by $t$. The proof of Lemma 2.1 places every exceptional parameter in a finite set or in one of the images $\pi_i(C_i(\mathbb Q))$ (v2, §2, p. 4).
- [Faltings' theorem (Mordell conjecture)](../../../../../AlgebraicGeometry/arithmetic-geometry/faltings-s-theorem/faltings.md) makes each $C_i(\mathbb Q)$ finite under the genus hypothesis (v2, §2, proof of Lemma 2.1, p. 4).

## Sources

- David Krumm, *A finiteness theorem for specializations of dynatomic polynomials*, *Algebra & Number Theory* **13** (2019), no. 4, 963–993. DOI: `10.2140/ant.2019.13.963`. [arXiv:1805.11152v2](https://arxiv.org/pdf/1805.11152v2), §1, (1.1) and Problem 1.3, p. 2; §2, Lemma 2.1 and its proof, p. 4.
