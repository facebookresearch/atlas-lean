# The Schatten-parametrix trace formula for the index

Let T:H_0→H_1 be Fredholm and S:H_1→H_0 a bounded parametrix with I−ST and I−TS in S_p for p≥1. For every integer k≥p, ind(T)=Tr((I−ST)^k)−Tr((I−TS)^k).

## Proof sketch

Replace S by the generalized inverse S_0 of T. Their difference is S_p because S−S_0=S(I−TS_0)+(ST−I)S_0, with the first error finite rank. Along their straight path the difference of the two trace powers has derivative zero by cyclicity and T(I−ST)=(I−TS)T. At S_0 the errors are the finite-rank kernel and cokernel projections.

## Depends on

- [Atkinson's compact-parametrix characterization](atkinson-compact-parametrix.md)
- [Schatten ideals and their norm conventions](../spectral-theory/schatten-operator-ideals.md)

## Proof depends on

- [Hölder multiplication for Schatten operators](../spectral-theory/schatten-holder-inequality.md)
- [The trace-class ideal and its basis-independent cyclic trace](../spectral-theory/trace-class-and-positive-trace/trace-class-ideal-and-cyclic-trace.md)

## Sources

- Alain Connes, Noncommutative Geometry, Academic Press, 1994 — [source edition](https://alainconnes.org/wp-content/uploads/book94bigpdf.pdf), IV §1 Proposition 4 trace-parametrix formula, p.303; explicit Schatten-path proof.
