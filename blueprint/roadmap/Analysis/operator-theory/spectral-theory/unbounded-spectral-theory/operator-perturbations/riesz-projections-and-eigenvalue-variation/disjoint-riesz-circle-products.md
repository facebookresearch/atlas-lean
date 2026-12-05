# Riesz projections for disjoint closed disks have zero products

Let A be a closed operator on a nonzero complex Banach space E. Let c_1,c_2∈C and r_1,r_2>0, with disjoint closed disks. Assume each boundary circle Γ_i lies in rho(A), and let P_i be its Riesz projection. Then P_1P_2=P_2P_1=0.

## Proof sketch

Use the common circle-path/Bochner-interval convention. The resolvents commute, and the first resolvent identity gives R(w)R(v)=(R(v)-R(w))/(w-v) for w∈Γ_1,v∈Γ_2. The compact continuous two-parameter integrand is Bochner integrable, so Fubini applies. For each v∈Γ_2, v lies outside the first closed disk: its exterior winding is zero, and scalar multiplication of the operator R(v) by 1/(w-v) is holomorphic on C minus {v}. The finite-cycle Banach Cauchy theorem therefore makes its Γ_1 integral zero. Reverse the integration order for the R(w)/(w-v) term and apply the same argument to Γ_2, with w outside its closed disk. Both terms vanish. Swapping the two circles gives the other product.

## Depends on

- [The Riesz spectral projection on a resolvent circle](riesz-spectral-projection.md)

## Proof depends on

- [The first resolvent identity for a closed operator](../../../../strongly-continuous-semigroups/analytic-semigroups/sectorial-resolvents/first-closed-operator-resolvent-identity.md)
- [Banach-valued Cauchy theorem for a finite homologous cycle](../bounded-holomorphy-and-graph-models/banach-cauchy-for-finite-cycles.md)
- [Winding number of a circle around an exterior point](../../../../../complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/winding-number-circle-path-of-not-mem-cl.md)
- [Is Piecewise C1 circle Path](../../../../../complex-analysis/cauchy-theory/winding-numbers-of-closed-piecewise-c1-paths/is-piecewise-c1-circle-path.md)
- [Banach circle-path and circle-integral comparison](../../../../../complex-analysis/cauchy-theory/finite-curve-and-banach-comparisons/banach-circle-path-integral-comparison.md)
- [Fubini's theorem for iterated integrals](../../../../../../MeasureTheory/integration/iterated-integrals/integral-integral-swap.md)
- [A continuous linear map commutes with an interval Bochner integral](../../../../../../MeasureTheory/integration/linear-and-affine-interval-comparisons/continuous-linear-map-interval-integral.md)
- [Continuous semilinear maps into a complete codomain are complete](../../../../bounded-operators/spaces-of-operators/continuous-linear-maps-complete.md)

## Sources

- Tosio Kato, *Perturbation Theory for Linear Operators*, corrected printing of the second edition (1980), Classics in Mathematics reprint, Springer, 1995, ISBN 3-540-58661-X — [source edition](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), III §6.4, (6.19)–(6.21), p. 178 (resolvent contour calculation), and the closing paragraph, p. 179, which states the projection product identity for disjoint curves lying outside one another.
