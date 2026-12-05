# Künneth isomorphism for Morava K-theory

Fix \(p\), \(n\ge0\), and a unital homotopy-associative multiplication on \(K(n)\). The
external product gives \(K(n)_*(X\wedge Y)\cong K(n)_*X\otimes_{K(n)_*}K(n)_*Y\), using
the right and left coefficient actions, for all spectra \(X,Y\).

## Proof sketch

A module over the graded-field spectrum \(K(n)\) is a sum of suspensions of \(K(n)\):
choose a homogeneous basis of homotopy groups and realize it by module maps. Apply this
to \(K(n)\wedge X\). Smashing the resulting free decomposition with \(Y\) identifies the
external product with the displayed tensor product.

## Depends on

- [Morava K-theory](../../../morava-k-theory.md)
- [The smash product of spectra](../../../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Module spectra over a ring spectrum](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Sources

- J. Lurie, Uniqueness of Morava K-Theory, Chromatic Homotopy Theory, Math 252x, 2010 — [checked edition](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Definition 3, Proposition 4 and Remark 6.
