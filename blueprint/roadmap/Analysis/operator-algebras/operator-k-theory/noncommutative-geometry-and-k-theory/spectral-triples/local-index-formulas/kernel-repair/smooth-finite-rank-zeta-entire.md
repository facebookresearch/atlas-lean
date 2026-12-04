# Entire traces of smooth finite-rank coefficients

Let $L$ be positive self-adjoint with spectrum bounded below by a positive constant, and let its smooth domain be $H_\infty$. For $S\in\mathcal F_\infty(H)$, $SL^{-z}$ extends to a finite-rank bounded operator for every $z\in\mathbb C$, and $z\mapsto\operatorname{Tr}(SL^{-z})$ is entire. For $S=\theta_{u,v}$ its value is $\langle v,L^{-z}u\rangle$. A bounded grading preserving $H_\infty$ may also be inserted before $S$ without changing this conclusion.

## Proof sketch

The smooth bra gives the bounded extension $SL^{-z}=\theta_{u,L^{-\bar z}v}$. Its finite-rank trace is the displayed inner product. Smooth vectors have spectral moments of every order; on a compact $z$-set these moments dominate $\lambda^{-z}$ and all logarithmic derivatives, while the positive lower bound controls the small end of the spectrum. Spectral differentiation under this domination proves holomorphy everywhere. Sum the finite-rank terms; a grading merely changes the smooth ket.

## Depends on

- [Finite-rank operators with smooth ket and bra](smooth-finite-rank-operators.md)
- [Trace-class operators on an arbitrary Hilbert space](../../../../../../operator-theory/spectral-theory/trace-class-and-positive-trace/trace-class-operators.md)

## Proof depends on

- [Self-adjointness of real measurable spectral integrals](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/unbounded-real-borel-calculus.md)
- [The spectral-integral norm identity](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/spectral-integral-norm-identity.md)
- [The two-sided smooth finite-rank star ideal](smooth-finite-rank-star-ideal.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), The entire smoothing difference in Lemma 6.3 and equation (6.1), p.107; finite-rank specialization.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, author edition dated 12 February 2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Spectral integration Theorem 3.1, pp.90–91; trace-class definition in section 6.3, pp.139–141.
