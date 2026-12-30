# Every finite subgroup is the kernel of a separable isogeny

For every finite subgroup $G$ of an elliptic curve there is a separable isogeny with kernel exactly $G$, unique up to an isomorphism of the target. Its target is written $E/G$.

Let $E$ be an elliptic curve over a field $k$ and let $G\subseteq E(\bar k)$ be a finite subgroup. Then:

1. (Geometric existence.) There are an elliptic curve $E'$ and a separable [isogeny](isogeny-of-elliptic-curves.md) $\varphi\colon E\to E'$, both defined over $\bar k$, with $\ker\varphi=G$; its degree is $\#G$.
2. (Uniqueness.) If $\psi\colon E\to E''$ is another separable isogeny over $\bar k$ with $\ker\psi=G$, there is a unique isomorphism $\iota\colon E'\to E''$ over $\bar k$ with $\psi=\iota\circ\varphi$.
3. (Descent.) If $k$ is perfect and $\sigma(G)=G$ for every $\sigma\in\operatorname{Gal}(\bar k/k)$, then $E'$ and $\varphi$ may be taken to be defined over $k$.

The curve $E'$, well defined up to isomorphism, is written $E/G$. The isogeny $\varphi$ itself is not unique: $-\varphi=[-1]\circ\varphi$ has the same kernel, and more generally $\iota\circ\varphi$ does for every [automorphism](../endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md) $\iota$ of $E'$, that is, every isomorphism $E'\to E'$ fixing the origin.

## Remarks

Item 2 follows Sutherland, Theorem 5.11, which states uniqueness up to an isomorphism of the target. Galbraith, Theorem 9.6.19, gives existence and says the isogeny is not necessarily unique, and his Exercise 9.6.20 discusses how non-uniqueness arises; De Feo, Proposition 25, states uniqueness without the qualification.

## Depends on

- [Geometric points of a Weierstrass curve](../../torsion-and-galois-representations/point-top-rep/galois-points.md), for the group $E(\bar k)$ and its $\operatorname{Gal}(\bar k/k)$-action
- [Subgroup](../../../../GroupTheory/group-basics/subgroup.md), in additive notation, for $G\le E(\bar k)$
- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md), for the hypothesis on $k$ in item 3
- [Composition of isogenies](comp.md), for $\iota\circ\varphi$ in item 2
- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md)
- [Automorphism groups of elliptic curves](../endomorphism-rings-and-complex-multiplication/automorphism-group-of-an-elliptic-curve.md)

## Proof depends on

- [Translations as automorphisms of the function field](../function-field-pullbacks-on-a-weierstrass-curve/trans-equiv-hom.md), for the faithful action of $G$ on $\bar k(E)$ by pullback
- [Fixed subfield of a monoid action](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/fixed-field-of-automorphisms.md), for the invariant field $\bar k(E)^G$
- [Artin's degree formula for a fixed field](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/artin-fixed-field-degree.md), for $[\bar k(E):\bar k(E)^G]=\#G$
- [Quotients of schemes by finite locally free equivalence relations](../../../schemes-and-morphisms/quotients-by-finite-locally-free-relations/exists-quotient-of-finite-locally-free-e.md), for the quotient and its kernel pair when each orbit lies in an affine open
- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md), for $\deg\varphi=\#\ker\varphi$ in item 1
- [Factorization through a separable isogeny](factorization-through-a-separable-isogeny.md), for unique factorization in the equal-kernel case of item 2

## Expansion

- The free action of $G$ by translations on the curve $E_{\bar k}$.
- The quotient theorem for a finite group acting freely on a smooth projective curve over $\bar k$: a smooth projective quotient with invariant function field and a finite étale projection whose fibres are the orbits.
- The Riemann–Hurwitz formula for finite étale covers of smooth projective curves.
- Descent of the quotient curve and map to a perfect field $k$ for a Galois-stable group of translations.

## Sources

- Andrew V. Sutherland, *18.783 Elliptic Curves*, MIT lecture notes, Spring 2021, [Lecture 5: Isogeny kernels and division polynomials](https://math.mit.edu/classes/18.783/2021/LectureNotes5.pdf), Theorem 5.11 and its proof sketch, pp. 5–6 (for items 1–3 of this page).
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.6.19 (existence) and Exercise 9.6.20.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 25, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch25.pdf) (numbering of the extended version), Section 25.1 and Corollary 25.1.7.
- Luca De Feo, "Mathematics of Isogeny Based Cryptography", lecture notes, arXiv:1711.04062v1 (2017), Proposition 25.
