# Projective roots of prescribed norm and lines in a twisted kernel

Let $q$ be a prime power, $n\ge 1$ and $E=\mathbb F_{q^n}$. Let $\sigma$ generate $\operatorname{Gal}(E/\mathbb F_q)$, with fixed field $\mathbb F_q$. For $y\in E$ put $y^{[i]}=\prod_{j=0}^{i-1}\sigma^j(y)$ for $i\ge 0$, with $y^{[0]}=1$ and $\sigma^0$ the identity. Write $N(y)=y^{[n]}$ for the norm to $\mathbb F_q$.

Take $d\ge 1$ and $a_0,\ldots,a_d\in E$ with $a_0a_d\ne 0$. For $L(x)=\sum_{i=0}^d a_i\sigma^i(x)$, write

$$
P_L(y)=\sum_{i=0}^d a_i y^{[i]},\qquad
L_\alpha(x)=\sum_{i=0}^d a_i\alpha^{[i]}\sigma^i(x).
$$

Fix $\lambda\in\mathbb F_q^\times$ and $\alpha\in E^\times$ with $N(\alpha)=\lambda$. There is a bijection from the one-dimensional $\mathbb F_q$-subspaces of $\ker(L_\alpha:E\to E)$ onto the set of $y\in E$ with $P_L(y)=0$ and $N(y)=\lambda$. On a line spanned by a nonzero $z$ the bijection is

$$
\mathbb F_q z\longmapsto \alpha\,\frac{\sigma(z)}{z}.
$$

## Depends on

- [Finite fields](../../../../FieldTheory/finite-fields/finite-field-existence.md) and [the cyclic Galois group of a finite field extension](../../../../FieldTheory/finite-fields/structure-of-finite-fields/galois-group-is-generated-by-frobenius.md)
- [Fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md)
- [Linear map](../../../modules/linear-map.md) and [submodule](../../../modules/submodule.md), for the kernel and its lines over $\mathbb F_q$.
- [The linear map of a $\sigma$-linearized polynomial](linearized-map.md)
- [The projective polynomial associated to a linearized polynomial](projective-polynomial.md)
- [Twisting the coefficients of a linearized polynomial](coefficient-twist.md)

## Proof depends on

- [Multiplicative Hilbert 90](../../../../FieldTheory/galois-theory/hilbert-90-and-galois-descent/multiplicative-hilbert-s-theorem-90.md) for the norm-one quotient $y/\alpha$, and the [fixed subfield](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md) for uniqueness of $z$ up to a nonzero base-field scalar.
- The evaluation identity in the proof of Proposition 3: for $z\ne 0$,

    $$
    P_L\!\left(\alpha\,\frac{\sigma(z)}{z}\right)=\frac{L_\alpha(z)}{z}.
    $$

## Sources

- Gary McGuire and John Sheekey, [*A Characterization of the Number of Roots of Linearized and Projective Polynomials in the Field of Coefficients*](https://arxiv.org/pdf/1806.05853v2), *Finite Fields and Their Applications* (2019). In arXiv:1806.05853v2, §§2–2.1, pp. 3–4, §2.2, p. 6, and §2.4, p. 9, for the definitions; §3.1, first two paragraphs of the proof of Proposition 3, p. 10, for the correspondence, and p. 11 for norm one.
- Mathlib, revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`, [the cyclic form of Hilbert 90](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RepresentationTheory/Homological/GroupCohomology/Hilbert90.lean#L130-L139) (`groupCohomology.exists_div_of_norm_eq_one`, stated with the reciprocal quotient).
