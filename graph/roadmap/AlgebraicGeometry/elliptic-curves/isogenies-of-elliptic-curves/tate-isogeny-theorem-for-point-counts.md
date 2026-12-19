# Tate's isogeny theorem: elliptic curves over a finite field with the same number of points are isogenous

Two elliptic curves over a finite field with the same number of rational points are isogenous over that field.

Let $\mathbb{F}_q$ be a finite field and $E$, $E'$ elliptic curves over $\mathbb{F}_q$ with

$$
\#E(\mathbb{F}_q)=\#E'(\mathbb{F}_q),
$$

equivalently with the same [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md) $a_q=q+1-\#E(\mathbb{F}_q)$. Then there is a nonzero [isogeny](isogeny-of-elliptic-curves.md) $E\to E'$ defined over $\mathbb{F}_q$. With [the converse](isogenous-curves-over-a-finite-field-have-the-same-number-of-points.md), two elliptic curves over $\mathbb{F}_q$ are isogenous over $\mathbb{F}_q$ exactly when they have the same number of rational points.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Frobenius trace](../point-counts-and-frobenius-traces/frobenius-trace.md)

## Proof depends on

- [The Tate module of an elliptic curve away from the characteristic is $\mathbb Z_\ell^2$](../galois-action-on-torsion-points/nonempty-basis-tate-module.md)

## Expansion

Choose a prime $\ell\ne\operatorname{char}\mathbb F_q$. On the rational Tate module $V_\ell(E)=T_\ell(E)\otimes_{\mathbb Z_\ell}\mathbb Q_\ell$ the $q$-power Frobenius has characteristic polynomial $X^2-a_qX+q$. Equality of point counts gives equality of these polynomials. Tate's Theorem 1(c) then gives an isogeny defined over $\mathbb F_q$. Its proof uses semisimplicity of Frobenius and the Main Theorem, which identifies $\operatorname{Hom}_{\mathbb F_q}(E,E')\otimes\mathbb Z_\ell$ with the $\mathbb Z_\ell$-linear maps of Tate modules commuting with the Galois action. A good expansion links the polynomial and semisimplicity, and separates injectivity from the finite-field surjectivity in this Galois-equivariant comparison. Galbraith also describes a route using complex multiplication (Remark 25.3.10).

De Feo states the equivalence as his Theorem 13 under the name Sato–Tate; it is Tate's isogeny theorem, as Galbraith names it.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), the paragraph after Theorem 9.7.4 and §9.10 (the Frobenius polynomial and its value at 1).
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 25, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf) (numbering of the extended version), opening paragraph of §25.3 and Remark 25.3.10.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, [arXiv:1711.04062v1](https://arxiv.org/abs/1711.04062v1) (2017), Theorem 13.
- J. Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Inventiones Mathematicae 2 (1966), 134–144, [paper](https://pazuki.perso.math.cnrs.fr/index_fichiers/Tate66.pdf), §1, Main Theorem, and §3, Theorem 1(c)(1)–(2).
