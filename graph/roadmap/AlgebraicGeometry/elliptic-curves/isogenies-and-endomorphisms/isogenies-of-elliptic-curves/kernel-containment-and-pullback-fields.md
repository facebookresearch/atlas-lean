# Kernel containment reverses the inclusion of pullback fields

Let $E_1,E_2,E_3$ be elliptic curves over an algebraically closed field $K$, and let
$\varphi\colon E_1\to E_2$ and $\psi\colon E_1\to E_3$ be nonzero
[isogenies](isogeny-of-elliptic-curves.md). Assume that $\varphi$ is separable and that
$\ker\varphi\subseteq\ker\psi$ on $K$-points. No separability assumption is made on $\psi$.

Write $K(E_i)$ for the function field of $E_i$. The images of the two
[pullbacks](pullback.md) inside $K(E_1)$ satisfy

$$
\psi^*K(E_3)\subseteq\varphi^*K(E_2).
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md), including the homomorphism property
- [The pullback of functions along a nonzero isogeny](pullback.md)

## Proof depends on

- [A separable isogeny gives a Galois extension of function fields](galois-extension-of-a-separable-isogeny.md)
- [Translations as automorphisms of the function field](../function-field-pullbacks-on-a-weierstrass-curve/trans-equiv-hom.md)
- [The order-reversing Galois correspondence](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-correspondence-and-fixed-fields/finite-galois-correspondence.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012),
  [extended and corrected Chapter 9, version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf),
  the inclusion in the proof sketch of Theorem 9.6.18, p. 176 (numbering of the extended version);
  [author's errata](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html), Section 9.6,
  Theorem 9.6.18, for the correction from $\psi$ to $\varphi$ in the separability hypothesis.
