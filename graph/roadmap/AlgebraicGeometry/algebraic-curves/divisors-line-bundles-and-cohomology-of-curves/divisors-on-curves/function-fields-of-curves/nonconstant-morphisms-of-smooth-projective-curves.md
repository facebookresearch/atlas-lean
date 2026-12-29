# Nonconstant morphisms of smooth projective curves are surjective with a finite extension of function fields

Let $k$ be an algebraically closed field, let $C_1$ and $C_2$ be smooth projective irreducible curves over $k$, and let $\varphi \colon C_1 \to C_2$ be a morphism over $k$ that is not constant on the
points $C_1(k)$. Then:

1. $\varphi$ maps $C_1(k)$ onto $C_2(k)$;
2. $\varphi$ maps the generic point of $C_1$ to that of $C_2$, so that $f \mapsto f \circ \varphi$ defines a homomorphism of fields $\varphi^* \colon k(C_2) \to k(C_1)$ over $k$, which is injective;
3. $k(C_1)$ is a finite extension of $\varphi^* k(C_2)$.

The degree $[k(C_1) : \varphi^* k(C_2)]$ is the *degree* of $\varphi$. Curves are integral schemes of dimension $1$, separated and of finite type over $k$.

## Depends on

- [Algebraically closed field](../../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Smooth morphisms of schemes](../../../../schemes-and-morphisms/etale-smooth-and-unramified-morphisms/smooth-morphisms/smooth-morphism-of-schemes.md)
- [Proper morphisms of schemes](../../../../schemes-and-morphisms/immersions-proper-and-quasi-finite-morphisms/proper-scheme-morphisms.md)

## Proof depends on

- [Finitely many algebraic elements generate a finite extension](../../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/finitely-generated-algebraic-extension-is-finite.md)
- [A curve function field has transcendence degree one](trdeg-eq-one-of-perfect-field.md), for the transcendence degree of the function fields

## Expansion

A good expansion adds the finiteness and flatness of $\varphi$, and the number of points in the fibres.

## Related topics

- [A finite morphism of curves has constant degree](../../../javanpeykar-s-bound-for-belyi-curves/belyi-s-theorem-proof/finite-morphism-of-curves-constant-degree.md): the constant rank of a finite morphism of curves.

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 8,
  [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch8.pdf) (numbering of the extended version), Lemma 8.1.3 and Theorem 8.1.5, for items 2 and 3, and Theorem 8.2.7, for item 1 (not read; unverified). The proof is derived here.
