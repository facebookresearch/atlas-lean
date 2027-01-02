# Twisting the coefficients of a linearized polynomial

Let $q$ be a prime power, $n\ge 1$ and $E=\mathbb F_{q^n}$. Fix an automorphism $\sigma$ of $E$ with fixed field $\mathbb F_q$. Let $L(x)=\sum_{i=0}^d a_i\sigma^i(x)$ with $d\ge 1$, $a_i\in E$ and $a_0a_d\ne 0$.

For $\alpha\in E$, the twist $L_\alpha$ multiplies the coefficient of $\sigma^i(x)$ by the product of the first $i$ conjugates of $\alpha$ in the order given by $\sigma$:

$$
L_\alpha(x)=\sum_{i=0}^d a_i\alpha^{[i]}\sigma^i(x),\qquad
\alpha^{[i]}=\prod_{j=0}^{i-1}\sigma^j(\alpha).
$$

Here $x\in E$, $\sigma^0$ is the identity and $\alpha^{[0]}=1$. The parameter may be zero; the definition does not require the twist to have degree $d$.

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md)
- [The projective polynomial associated to a linearized polynomial](projective-polynomial.md), for the products $\alpha^{[i]}$.

## Proof depends on

None.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, for $L$ and $\sigma$; §2.2, p. 6, for the powers; §2.4, first display, p. 9, for $L_\alpha$.
