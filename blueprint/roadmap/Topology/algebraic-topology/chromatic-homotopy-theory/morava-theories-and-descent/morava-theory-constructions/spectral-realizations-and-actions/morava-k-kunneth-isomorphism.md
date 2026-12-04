# Künneth isomorphism for Morava K-theory

Fix \(p\), \(n\ge0\), and a unital homotopy-associative multiplication on \(K(n)\). The
external product gives \(K(n)_*(X\wedge Y)\cong K(n)_*X\otimes_{K(n)_*}K(n)_*Y\), using
the right and left coefficient actions, for all spectra \(X,Y\).

The same external-product formula also holds for \(K(\infty)=H\mathbb F_p\),
for all spectra \(X,Y\). Together with the existing height-zero convention
\(K(0)=H\mathbb Q\), this includes all \(0\le t\le\infty\). At each such height,
a nonzero homology map has nonzero tensor powers over the corresponding graded field.
The infinity convention is an additional test when the target of a nilpotence statement
is arbitrary.

## Proof sketch

A module over the graded-field spectrum \(K(n)\) is a sum of suspensions of \(K(n)\):
choose a homogeneous basis of homotopy groups and realize it by module maps. Apply this
to \(K(n)\wedge X\). Smashing the resulting free decomposition with \(Y\) identifies the
external product with the displayed tensor product.

For the additional mod-p endpoint, choose a homogeneous basis of
\((H\mathbb F_p)_*X\), represent it by sphere maps into \(H\mathbb F_p\wedge X\),
and extend with the actual multiplication and unit of \(H\mathbb F_p\).
The resulting wedge map is an isomorphism on all homotopy groups, hence an equivalence.
Smashing with \(Y\) gives the displayed tensor product. A vector with nonzero image
under a nonzero homology map has nonzero tensor powers over the field. This is the
homotopy-ring field-wedge proof of Hopkins–Smith, and it does not construct or clear
the separate general E1/right-module/Kop basis model.

## Depends on

- [Morava K-theory](../../../morava-k-theory.md)
- [The smash product of spectra](../../../../stable-homotopy-theory/smash-product-of-spectra.md)
- [Module spectra over a ring spectrum](../../../../stable-homotopy-theory/stable-structure/stable-limits-and-exactness/module-spectra.md)

## Sources

- J. Lurie, Uniqueness of Morava K-Theory, Chromatic Homotopy Theory, Math 252x, 2010 — [checked edition](https://people.math.harvard.edu/~lurie/252xnotes/Lecture24.pdf), Definition 3, Proposition 4 and Remark 6.

- M. J. Hopkins and J. H. Smith, *Nilpotence and stable homotopy theory II*, Annals of Mathematics 148 (1998), 1–49 — [checked original journal source](https://doi.org/10.2307/120991), §1.2, K(0) and K(∞) conventions, printed p. 11; Propositions 1.4–1.5 and their full field-wedge/external-product proofs, printed p. 12.
- D. C. Ravenel, *Localization with respect to certain periodic homology theories*, American Journal of Mathematics 106 (1984), 351–414 — [checked journal source](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mypapers/loc.pdf), Theorem 2.1(h), the field-wedge proof for K(n) and ordinary mod-p homology, printed pp. 362–363.
