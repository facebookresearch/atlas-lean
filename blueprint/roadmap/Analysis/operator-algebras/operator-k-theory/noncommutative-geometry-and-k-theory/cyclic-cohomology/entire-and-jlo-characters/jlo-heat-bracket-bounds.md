# Heat-bracket bounds for JLO transgression

For a theta-summable self-adjoint D and bounded X_0,…,X_q, the simplex heat bracket has absolute value at most Tr(e^−D²)∏||X_j||/q!. If one bounded factor is replaced by DY or YD, the form-interpreted bracket is absolutely integrable and is bounded by C_q Tr(e^−D²/2)||Y|| times the remaining operator norms, with finite C_q.

## Proof sketch

For the bounded bracket use Schatten Hölder. For a D insertion, split an adjacent heat interval and use ||De^−tD²||≤(2et)^−1/2. The remaining heat intervals have total at least 1/2, so Hölder uses Tr(e^−D²/2). The simplex integral of an interval’s t^−1/2 singularity is finite. These estimates justify trace-norm Duhamel integration and cyclic rearrangements; on a compact bounded-perturbation path the heat bounds are uniform.

## Depends on

- [Scaled JLO heat brackets](jlo-heat-bracket.md)

## Proof depends on

- [Hölder multiplication for Schatten operators](../../../../../operator-theory/spectral-theory/schatten-holder-inequality.md)
- [Self-adjointness of real measurable spectral integrals](../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/unbounded-real-borel-calculus.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../../../operator-theory/spectral-theory/trace-class-and-positive-trace/trace-class-ideal-and-cyclic-trace.md)
- [Theta summability under bounded self-adjoint perturbation](../../spectral-triples/summability-and-index-pairings/bounded-perturbation-theta-summability.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV §8 Theorem 21 heat/commutator construction, pp.416–417; explicit spectral and simplex estimate.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Appendix A Definition A.1, pp.117–118; the estimates here require all positive heat times, rather than finite regularity.
