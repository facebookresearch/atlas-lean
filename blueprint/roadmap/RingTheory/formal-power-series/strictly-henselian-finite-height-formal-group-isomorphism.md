# Exact finite-height formal groups become isomorphic over a strict henselian ring

For a strictly henselian F_p-algebra A, any two one-dimensional commutative formal group laws with p-series of exact finite height n, with the leading height-n coefficient a unit, are isomorphic. The isomorphism need not be strict.

## Proof sketch

Cartier p-typicalization reduces to comparing each law with the Honda height-n law. The p-typical coordinate equation first chooses a unit t_0 solving a separable (p^n-1)-power equation. Inductively it chooses t_i solving t_i^(p^n)-a_i t_i=c_i, with a_i a unit. Residue-field separable closedness gives a simple root, and henselian lifting gives a ring root. The coefficient choices produce the formal isomorphism. This is the published field proof extended by the checked simple-root lifting argument.

## Depends on

- [Strictly henselian local rings](../local-rings/henselization/strictly-henselian-local-ring.md)
- [p-typical formal group laws](../../Topology/algebraic-topology/complex-oriented-cohomology/p-typical-formal-groups.md)
- [One-dimensional formal group laws](formal-group-law.md)

## Proof depends on

- [Cartier p-typification by a strict coordinate change](../../Topology/algebraic-topology/complex-oriented-cohomology/bordism-orientations-and-realization/formal-groups-and-orientations/p-typical-formal-groups/cartier-p-typification.md)

## Sources

- D. C. Ravenel, Complex Cobordism and Stable Homotopy Groups of Spheres, AMS Chelsea, second edition, 2004 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/mybooks/ravenel.pdf), TheoremA2.2.12 and its p-typical recursive equation(A2.2.13), pp366--367; TheoremA2.1.18 for p-typicalization.
- The Stacks Project, fixed commit a04446e57ec1fbc252a871afcec7752fb2807b14, algebra.tex — [source edition](https://github.com/stacks/stacks-project/blob/a04446e57ec1fbc252a871afcec7752fb2807b14/algebra.tex), Definition-henselian, lines42075--42099; the recursive polynomials have unit derivatives.
- A. Yuan, Examples of chromatic redshift in algebraic K-theory, Journal of the European Mathematical Society — [source edition](https://doi.org/10.4171/jems/1527), Proof ofTheoremA followingLemma4.6, p9, uses the exact-height strict-henselian isomorphism case.
