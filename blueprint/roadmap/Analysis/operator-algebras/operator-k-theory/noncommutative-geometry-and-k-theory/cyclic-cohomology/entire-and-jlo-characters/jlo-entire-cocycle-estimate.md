# The entire JLO cocycle and its factorial bound

The even and unscaled odd JLO sequences are entire (b,B) cocycles. If ||π(a)||≤C_0||a|| and ||[D,π(a)]||≤C_1||a||, then ||JLO_n||≤Tr(e^−D²)C_0 C_1^n/n!.

## Proof sketch

Schatten Hölder applied with heat exponents 1/t_i bounds each integrand by the time-one heat trace times the operator norms; the simplex supplies 1/n!. The entire growth condition follows. Duhamel expansion of the heat factors and the commutator Leibniz rule cancel adjacent simplex faces, giving bJLO_(n−1)+BJLO_(n+1)=0.

## Depends on

- [The even JLO cochains](even-jlo-cocycle.md)
- [The unscaled odd JLO cochains](odd-unscaled-jlo-cocycle.md)

## Proof depends on

- [Hölder multiplication for Schatten operators](../../../../../operator-theory/spectral-theory/schatten-holder-inequality.md)
- [The trace-class ideal and its basis-independent cyclic trace](../../../../../operator-theory/spectral-theory/trace-class-and-positive-trace/trace-class-ideal-and-cyclic-trace.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV §8 Theorem 21 and displayed b/B cancellation, pp.416–417.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Appendix A Definition A.1 and cocycle statement, pp.117–118.
