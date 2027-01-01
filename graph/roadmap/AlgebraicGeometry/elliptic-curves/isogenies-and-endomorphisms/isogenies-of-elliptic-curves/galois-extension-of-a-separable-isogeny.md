# A separable isogeny gives a Galois extension of function fields

Let $K$ be an algebraically closed field and let $\varphi\colon E_1\to E_2$ be a nonzero separable
[isogeny](isogeny-of-elliptic-curves.md) of elliptic curves over $K$. Write $K(E_i)$ for the
function field of $E_i$ and $\varphi^*K(E_2)$ for the image of $K(E_2)$ in $K(E_1)$ under pullback.

Let $\ker\varphi$ denote the kernel on $K$-points. For $T\in\ker\varphi$, write
$\tau_T\colon E_1\to E_1$ for translation by $T$, given by $P\mapsto P+T$.
Then $K(E_1)/\varphi^*K(E_2)$ is Galois, and pullback by these translations gives the
following group isomorphism:

$$
\ker\varphi \xrightarrow{\ \sim\ } \operatorname{Gal}\bigl(K(E_1)/\varphi^*K(E_2)\bigr),
\qquad T\longmapsto \tau_T^*,\qquad \tau_T^*(f)=f\circ\tau_T\quad(f\in K(E_1)).
$$

## Depends on

- [Algebraically closed field](../../../../FieldTheory/extensions-and-closure/algebraic-closures/algebraic-closure-and-polynomial-roots/algebraically-closed-field.md)
- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md), including the homomorphism property
- [The pullback of functions along a nonzero isogeny](pullback.md)
- [Pullback along a translation](../function-field-pullbacks-on-a-weierstrass-curve/trans-pull.md)
- [Translation automorphism](../function-field-pullbacks-on-a-weierstrass-curve/trans-equiv.md)
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md), for the Galois group
- [Isomorphism of groups](../../../../GroupTheory/group-basics/homomorphisms-and-isomorphism-theorems/group-isomorphism.md)

## Proof depends on

- [The function field extension of an isogeny is finite](../finite-dimensional-field-range-pullback.md)
- [The kernel of a nonzero isogeny has order its separable degree](kernel-order-equals-separable-degree.md)
- [Translations as automorphisms of the function field](../function-field-pullbacks-on-a-weierstrass-curve/trans-equiv-hom.md)
- [An element whose automorphic images are linearly independent](../../../../FieldTheory/galois-theory/finite-galois-extensions/independent-automorphic-images-of-an-element/an-element-whose-automorphic-images-are-linearly.md),
  for the extension degree as an upper bound on the number of automorphisms fixing the base field
- [Four equivalent characterizations of finite Galois extensions](../../../../FieldTheory/galois-theory/finite-galois-extensions/galois-extension-characterization.md)

## Sources

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012),
  [extended and corrected Chapter 9, version 2.0](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf),
  proof sketch of Theorem 9.6.18, p. 176 (numbering of the extended version), for the algebraically
  closed case; see the [author's errata](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html),
  Section 9.6, Theorem 9.6.18, for the separability hypothesis.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf), BookSurge
  (2006), Chapter I, §4, paragraph after Proposition 4.23, p. 41, for pullback by composition;
  Chapter II, §1, “Isogenies”, pp. 49–50, for the group homomorphism and quotient by the kernel.
