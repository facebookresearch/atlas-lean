# Excluded-isotropy cells do not change mapping classes

In a normal-quotient setting, let $A$ be based $G$-CW and let $T$ be based CGWH with $T^H$ based contractible for every closed $H$ not containing $N$. Restriction gives a bijection $[A,T]_G\to[A^N,T]_G$.

## Proof sketch

Starting with the fixed subcomplex, attach the other orbit cells. Their fixed targets are contractible, so the cell extension lemma extends maps and relative homotopies. Induction gives existence and uniqueness of the extension homotopy class. Compatible stage maps and homotopies are continuous on the skeletal weak union; the cylinder and closed-colimit statements supply the same conclusion for homotopies. This is a mapping-class statement, not a bijection of individual maps.

## Depends on

- [Normal fixed points form the quotient CW subcomplex](normal-fixed-cw-subcomplex.md)
- [Extension over a cell with contractible fixed target](excluded-isotropy-cell-extension.md)
- [Based equivariant homotopies and their classes](equivariant-based-homotopy.md)

## Proof depends on

- [Orbit-boundary inclusions have the G-HEP](orbit-disk-boundary-g-hep.md)
- [Scalar smash commutes with closed cell colimits](../geometric-fixed-point-support/closed-space-support/scalar-smash-closed-colimits.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with contributions by J. E. McClure, Equivariant Stable Homotopy Theory, LNM1213, Springer1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), ChapterII §9, Proposition9.3 and proof; normal-subgroup specialization following it.
