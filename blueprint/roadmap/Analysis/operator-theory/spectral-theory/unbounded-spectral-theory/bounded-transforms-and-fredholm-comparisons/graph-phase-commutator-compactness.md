# Graph commutators give compact phase commutators

Let D be invertible self-adjoint with compact resolvent on a complex Hilbert space, and a∈A_D. For f(x)=x/sqrt(1+x²), both [f(D),a] and [sign(D),a] are compact. Moreover $\|[f(D),a]\|\le\|[D,a]\|$.

## Proof sketch

The full domain condition gives [R_D(z),a]=−R_D(z)[D,a]R_D(z). Apply the finite paired-resolvent truncation formula. Its commutator differences converge in norm because the two resolvent bounds give the integrable tail2||[D,a]||/(1+t²), and the strong individual limit identifies the norm limit. Each resolvent product is compact. Finally sign(D)−f(D) is compact by the vanishing-at-infinity extension across the invertible spectral gap, so its commutator with bounded a is compact as well.

## Depends on

- [The bounded-commutator graph algebra](../../../../operator-algebras/operator-k-theory/noncommutative-geometry-and-k-theory/spectral-triples/summability-and-index-pairings/bounded-commutator-banach-algebra.md)
- [Resolvent truncations of the self-adjoint bounded transform](bounded-transform-resolvent-truncations.md)

## Proof depends on

- [Nonreal resolvents of a self-adjoint operator](../self-adjoint-nonreal-resolvent.md)
- [Compactness of a vanishing-at-infinity spectral function](../compact-resolvents/compact-resolvent-c0-calculus.md)
- [A compact-resolvent operator has a gap and a bounded partial inverse](compact-resolvent-gap-and-partial-inverse.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Nonreal resolvents, Theorem2.18/(2.81), and spectral integration, pp.74,77,90–94; the paired commutator argument and norm bound are the explicit deduction.
