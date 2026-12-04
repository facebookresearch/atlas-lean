# Positive inverses preserve the bounded-commutator graph algebra

Let D be self-adjoint on a complex Hilbert space and let A_D be its bounded-commutator Banach star algebra. If b=b*∈A_D and b≥cI for c>0, then b has an inverse in A_D and

$$[D,b^{-1}]=-b^{-1}[D,b]b^{-1}$$

on the full original domain. In particular $b^{-1}$ preserves DomD.

## Proof sketch

Choose M>max(c,||b||) and set K=I−b/M, with ||K||≤q=1−c/M<1. The Leibniz rule gives ||[D,K^n]||≤n q^(n−1)||[D,K]|| for n≥1. Consequently ΣK^n converges in the actual graph norm ||a||+||[D,a]||, even if ||K|| in that stronger norm exceeds1. Completeness gives $b^{-1}=M^{-1}ΣK^n$ in A_D. The two inverse equations and the graph derivation give the displayed commutator identity on DomD. The zero Hilbert space has the same identity directly.

## Depends on

- [The bounded-commutator graph algebra](../../../../operator-algebras/operator-k-theory/noncommutative-geometry-and-k-theory/spectral-triples/summability-and-index-pairings/bounded-commutator-banach-algebra.md)

## Proof depends on

- [The bounded measurable spectral star representation](../bounded-borel-functional-calculus.md)

## Sources

- Bruce Blackadar, Operator Algebras, Encyclopaedia of Mathematical Sciences122, Springer, 2006, corrected author copy — [source edition](https://bruceblackadar.com/Mathematics/Cycr.pdf), II.1.3.1–2, Banach-series/Neumann argument, p.55; the stronger graph-norm convergence follows from the displayed Leibniz estimate.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics99, AMS, 2009, author edition dated12February2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Closedness and graph norm, section2.2, p.64.
