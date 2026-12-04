# Based equivariant homotopies and their classes

For based CGWH $G$-spaces, a based equivariant homotopy $f_0\simeq_G f_1$ is a continuous $H:I\times A\to B$ with trivial action on $I$, equivariant in $A$, satisfying $H(0,a)=f_0(a)$, $H(1,a)=f_1(a)$ and $H(t,*)=*$ for all $t$. Write $[A,B]_G$ for based equivariant maps modulo such homotopies; a relative homotopy has prescribed restriction on the stated subspace.

## Construction

Constant, reversed and concatenated ordinary based homotopies retain equivariance and the fixed basepoint, so this is an equivalence relation. Composition with equivariant based maps preserves it. Swap cylinder factors to compare the time-first and space-first conventions. This constrains the existing ordinary based-homotopy construction, without assigning a new Lean declaration.

## Depends on

- [Homotopies fixing the basepoint](../../../based-spaces-and-maps/homotopy-products-and-retracts/based-homotopy.md)
- [Based spaces with a compact-Lie action](../point-set-universe-models/compact-lie-based-g-spaces.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with contributions by J. E. McClure, Equivariant Stable Homotopy Theory, LNM1213, Springer1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), Chapter I §1, homotopies in G-spaces and notation for based homotopy classes.
