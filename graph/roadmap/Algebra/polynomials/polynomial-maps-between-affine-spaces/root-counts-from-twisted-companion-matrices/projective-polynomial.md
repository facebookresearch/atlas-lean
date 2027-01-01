# The projective polynomial associated to a linearized polynomial

Let $q$ be a prime power, $n\ge 1$ and $E=\mathbb F_{q^n}$. Let $\sigma$ be an automorphism of $E$ fixing precisely $\mathbb F_q$. For $y\in E$ and an integer $i\ge 0$, put

$$
y^{[i]}=\prod_{j=0}^{i-1}\sigma^j(y),\qquad y^{[0]}=1.
$$

Here $\sigma^0$ is the identity, and the empty product is $1$ even at $y=0$.

For $d\ge 1$ and $a_0,\ldots,a_d\in E$ with $a_0a_d\ne 0$, let $L(x)=\sum_{i=0}^d a_i\sigma^i(x)$. Its associated projective polynomial has values on $E$ given by

$$
P_L(y)=\sum_{i=0}^d a_i y^{[i]}.
$$

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md)

## Proof depends on

None.

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, for the automorphism and equation (1); §2.2, p. 6, for the bracket powers and $P_L$.
