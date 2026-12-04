# The isolated smooth kernel projection

Under the compact-resolvent hypotheses, $K=\mathbf 1_{\{0\}}(D)$ is finite rank and has range in $H_\infty$. It preserves $\operatorname{Dom}D$, and $DK=0$ on $H$ while $KD=0$ on $\operatorname{Dom}D$. There is $\varepsilon>0$ such that $\|D\xi\|\ge\varepsilon\|\xi\|$ for $\xi\in\operatorname{Dom}D\cap(\ker D)^\perp$. If a unitary grading $\Gamma$ preserves the domain and anticommutes with $D$, then $K\Gamma=\Gamma K$.

## Proof sketch

The window $P_1H$ is finite dimensional and reduces $D$; diagonalize its self-adjoint restriction and choose a positive lower bound on its nonzero eigenvalues. Outside that window the spectral norm identity gives a lower bound of one. Kernel vectors belong to every power domain, and self-adjointness gives $KD=0$. A grading which anticommutes with $D$ preserves both the kernel and its orthogonal complement, so it commutes with the orthogonal projection. The empty nonzero-eigenvalue case is covered by taking the bound one on the zero complement.

## Depends on

- [Finite spectral windows for a compact-resolvent operator](compact-resolvent-spectral-windows.md)
- [The smooth domain of a spectral operator](../../../../operator-algebras/operator-k-theory/noncommutative-geometry-and-k-theory/spectral-triples/local-index-formulas/differential-calculus/spectral-smooth-domain.md)

## Proof depends on

- [The spectral-integral norm identity](../spectral-integral-norm-identity.md)
- [The bounded measurable spectral star representation](../bounded-borel-functional-calculus.md)

## Sources

- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, author edition dated 12 February 2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 6.6, p.136, and the discrete-spectrum convention (6.27), p.145.
- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Section 6.1 and Example 6.2, pp.106–107.
