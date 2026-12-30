# An isogeny factors through a separable isogeny with contained kernel

Let $k$ be a field with algebraic closure $\bar k$, and let $E_1,E_2,E_3$ be elliptic curves
over $k$. Consider [isogenies](isogeny-of-elliptic-curves.md) $\varphi\colon E_1\to E_2$ and
$\psi\colon E_1\to E_3$ over $\bar k$. Suppose that $\varphi$ is nonzero and separable and that
$\ker\varphi\subseteq\ker\psi$ as subgroups of $E_1(\bar k)$, allowing equality.

There is a unique isogeny $\lambda\colon E_2\to E_3$ over $\bar k$ such that

$$
\psi=\lambda\circ\varphi .
$$

The isogeny $\psi$ need not be separable. The case $\psi=0$ is included, with $\lambda=0$.
If $k$ is perfect and both $\varphi$ and $\psi$ are defined over $k$, then $\lambda$ is defined
over $k$ as well.

## Depends on

- [Isogeny of elliptic curves](isogeny-of-elliptic-curves.md), including surjectivity on geometric points for nonzero isogenies
- [Composition of isogenies](comp.md)
- [Perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/perfect-field.md)

## Proof depends on

- [Kernel containment reverses the inclusion of pullback fields](kernel-containment-and-pullback-fields.md), for $\psi\ne 0$
- [Function-field embeddings and morphisms of smooth projective plane curves](function-field-embeddings-and-plane-curve-morphisms.md)
- [Pullback of a composite](pullback-comp.md)
- [Morphisms over an algebraic extension descend to a finite subextension](../../../schemes-and-morphisms/properties-of-morphisms/exists-intermediate-field-finite-dimensi.md),
  for a field of definition $k\subseteq L\subseteq\bar k$ of $\lambda$ with $[L:k]<\infty$
- [Separability of algebraic extensions of a perfect field](../../../../FieldTheory/extensions-and-closure/separable-and-purely-inseparable-extensions/separable-contraction-of-irreducible-polynomials/algebraic-extensions-of-perfect-fields.md),
  for the finite Galois enlargement $M/k$ given by the normal closure of $L/k$ in $\bar k$
- [Effective epimorphisms under extension of scalars](../../../schemes-and-morphisms/properties-of-morphisms/finite-fields-of-definition-of-morphisms/effective-epi-of-is-pullback-spec-map-al.md),
  for checking equality of morphisms over $M$ after base change to $\bar k$
- [Galois descent of morphisms over a finite Galois extension](../../../schemes-and-morphisms/properties-of-morphisms/finite-fields-of-definition-of-morphisms/exists-unique-pullback-map-left-eq-of-fo.md),
  for $M/k$

## Sources

The extended Chapter 9 of Galbraith prints the separability hypothesis on $\psi$; the author's errata correct it to $\varphi$, as here and as in Silverman, Corollary III.4.11, which Charles, Goren and Lauter quote.

- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012); extended and corrected version 2.0 of Chapter 9, [author's copy](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf) (numbering of the extended version), Theorem 9.6.18.
- Steven D. Galbraith, [errata to *Mathematics of Public Key Cryptography*](https://www.math.auckland.ac.nz/~sgal018/crypto-book/crypto-book.html), entry for Section 9.6, Theorem 9.6.18.
- Denis X. Charles, Eyal Z. Goren, Kristin E. Lauter, "Cryptographic Hash Functions from Expander Graphs", *Journal of Cryptology* 22 (2009) 93–113, [doi:10.1007/s00145-007-9002-x](https://doi.org/10.1007/s00145-007-9002-x), Section 5.2.1.
- Steven D. Galbraith, *Mathematics of Public Key Cryptography*, Cambridge University Press (2012),
  extended and corrected version 2.0 (numbering of that version):
  [Chapter 9](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch9.pdf), Definition 9.6.1 and
  Theorem 9.6.3 for the zero map convention and surjectivity;
  [Chapter 5](https://www.math.auckland.ac.nz/~sgal018/crypto-book/ch5.pdf), §5.1, opening paragraph,
  Definition 5.5.29 and Lemma 5.5.30 for the perfect-field convention and descent.
- J. S. Milne, [*Elliptic Curves*](https://www.jmilne.org/math/Books/ectext6.pdf), BookSurge
  (2006), Chapter I, §5, pp. 42–44, especially Proposition 5.5, for descent of morphisms
  of nonsingular projective curves over an algebraically closed extension with fixed field $k$.
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`,
  for the normal closure $M$: [containment of $L$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Normal/Closure.lean#L230-L231),
  [finiteness over $k$](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Normal/Closure.lean#L173-L177)
  and [the Galois property for separable $L/k$ in a normal extension](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/Galois/Basic.lean#L602-L608);
  [normality of the algebraic closure](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/FieldTheory/IsAlgClosed/Basic.lean#L290-L293).
