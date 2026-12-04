# The positive-degree simple-pole residue formula

Assume the invertible residue datum has only simple zeta poles. For p>0 of its parity, the general-pole formula replaces GammaEuler(s+p/2+|k|) inside each residue by GammaEuler(p/2+|k|) outside it, with the same finite index set and coefficients. Even degree zero still uses Res_(s=0)[GammaEuler(s)Tr(Gamma a_0 Delta^−s)].

## Proof sketch

For p>0, p/2+|k| is positive, so the gamma function is holomorphic near the evaluation point. When the zeta factor has pole order at most one, only the constant Taylor coefficient of gamma contributes to the residue. The gamma-at-zero pole in degree zero requires the displayed separate treatment. The shared coefficient-model hold and general-pole cochain realization remain prerequisites.

## Depends on

- [Residue-admissible spectral data](../differential-calculus/residue-spectral-datum.md)
- [The residue formula with arbitrary finite pole order](residue-formula-general-poles.md)
- [Coefficient Hochschild cochains](../../../../../../../CategoryTheory/homological-algebra/hochschild-and-cyclic-homology/bar-resolutions-and-comparisons/hochschild-cochain-complex.md)

## Proof depends on

- [Analyticity of the Gamma function](../../../../../../special-functions/gamma-function/digamma-and-trigamma-functions/analytic-at-gamma.md)

## Expansion

- Retain the generic coefficient cochain hold and identify the residue formula with its realized Phi component.
- Prove the holomorphic-factor residue rule under the stated simple-pole hypothesis; degree zero uses the separate gamma-pole formula.

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Theorem5.6 constants and Remark5.7, pp.105–106; Definition4.35, p.102.
- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), III §1 Definition5 and the Hochschild coboundary, p.192; coefficient model reused with its existing construction hold.
