# Geometric genus criterion for finite dynatomic exceptional sets

**Proposition 2.4 (Krumm).** Let $n\geq 1$ be an integer, let $t$ be an indeterminate, and set $\phi(X)=X^2+t$. With $\phi^{\circ d}$ denoting iteration and $\mu$ the Möbius function, put

$$
\Phi_n(t,X)=\prod_{d\mid n}\bigl(\phi^{\circ d}(X)-X\bigr)^{\mu(n/d)}.
$$

Let $N$ be a splitting field of $\Phi_n$ over $\overline{\mathbb Q}(t)$, where $\overline{\mathbb Q}$ is an algebraic closure of $\mathbb Q$, and set $G=\operatorname{Gal}(N/\overline{\mathbb Q}(t))$. Choose one representative $M_i$ of each conjugacy class of maximal proper subgroups of $G$. Suppose every fixed field $N^{M_i}$ has genus greater than one. Then there are only finitely many rational $c$ for which the Galois group of $\Phi_n(c,X)$ over $\mathbb Q$ is not isomorphic to the Galois group of $\Phi_n(t,X)$ over $\mathbb Q(t)$. Here $\Phi_n(c,X)$ is obtained by evaluating the coefficients of the polynomial at $t=c$.

## Depends on

- [Every polynomial over a field has a splitting field](../../../../extensions-and-closure/normal-extensions-and-splitting-fields/splitting-field-existence.md)
- [The order-reversing Galois correspondence](../../galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Proof depends on

- [Extension of constants preserves dynatomic Galois groups and fixed-field genera](constant-extension-of-dynatomic-splitting-fields.md) transfers the genus hypothesis to the fixed fields of the corresponding maximal proper subgroups over $\mathbb Q(t)$ (v2, §2, Proposition 2.2, pp. 4–5, and Proposition 2.4, p. 6).
- [Arithmetic genus criterion for finite dynatomic exceptional sets](arithmetic-genus-criterion.md) then gives finiteness over the full set of rational parameters (v2, §2, Lemma 2.1, p. 4, and Proposition 2.4, p. 6).

## Sources

- David Krumm, *A finiteness theorem for specializations of dynatomic polynomials*, *Algebra & Number Theory* **13** (2019), no. 4, 963–993. DOI: `10.2140/ant.2019.13.963`. [arXiv:1805.11152v2](https://arxiv.org/pdf/1805.11152v2), §1, (1.1) and Problem 1.3, p. 2; §2, Lemma 2.1 and Proposition 2.2, pp. 4–5, and Proposition 2.4, p. 6.
