# G-contractibility of the space of universe isometries

If U' is a representation universe and a G-linear isometry f:U→U' is given, I(U,U') is G-contractible. The contraction need not fix f; it ends at the G-fixed isometry β⁻¹ι₂f.

## Proof sketch

Choose a G-equivariant isometric path H₁ from id_{U'} to α. One explicit version implements α on the first n copy labels by finite rotations of identical representation copies, fixing previously completed labels; use successive time intervals ending at1. On each fixed finite source stage the path is eventually constant, which proves continuity at1. This supplies the normalization of the path used in the source. Put H₂(s)(v)=((1−s)v,sv)/sqrt((1−s)²+s²), a G-linear isometry U→U⊕U. Define H(t,a)=H₁(2t)a for t≤1/2, and H(t,a)=β⁻¹(a⊕f)H₂(2t−1) for t≥1/2. At the join both formulas equal αa because βα=ι₁. The endpoints are a and β⁻¹ι₂f. Every operation is G-equivariant and continuous in the compactly generated function topology.

## Depends on

- [The function G-space of universe isometries](universe-linear-isometry-g-space.md)
- [Even and odd copies of a representation universe](doubled-copy-universe-isometries.md)

## Proof depends on

- [compact source closed union factorization](../../geometric-fixed-point-support/closed-space-support/compact-source-closed-union-factorization.md)

## Sources

- L. G. Lewis Jr., J. P. May and M. Steinberger, with J. E. McClure, Equivariant Stable Homotopy Theory, Lecture Notes in Mathematics 1213, Springer, 1986 — [checked source](https://www.math.uchicago.edu/~may/BOOKS/equi.pdf), II Lemma1.5, printed pp.60–61, complete contraction proof.
