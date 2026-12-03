# Cells of a bundle Thom space

For a real rank-n bundle on CW X, the Thom space has a CW model with one common basepoint and one(p+n)-cell for each p-cell of X. The filtration over X^p has relative quotient a wedge of S^(p+n).

## Proof sketch

Pull the bundle back to each characteristic disk D^p and choose an orthonormal trivialization there. The new relative Thom piece is (D^p×D^n)/(S^(p−1)×D^n∪D^p×S^(n−1)), a(p+n)-sphere. Its boundary glues through the already constructed lower-base Thom filtration. Induction gives the CW model and the relative quotients, with the n=0 case reducing to X_+.

## Depends on

- [The Thom space of a real bundle](real-vector-bundle-thom-space.md)

## Proof depends on

- [A CW subcomplex is a cofibration](../../../../../algebraic-topology/homotopy-theory/cw-pair-cofibration.md)

## Sources

- Allen Hatcher, Algebraic Topology, Cambridge University Press, 2002 — [source edition](https://pi.math.cornell.edu/~hatcher/AT/AT.pdf), Theorem4D.10, skeletal disk-bundle argument; explicit characteristic-disk relative-cell construction.
- J. F. Adams, Stable Homotopy and Generalised Homology, Chicago Lectures in Mathematics, University of Chicago Press,1974 — [source edition](https://www.sas.rochester.edu/mth/sites/doug-ravenel/otherpapers/Adams-SHGH-ocr.pdf), PartI§2 and PartIII Example2.4, Thom complexes from base cells.
