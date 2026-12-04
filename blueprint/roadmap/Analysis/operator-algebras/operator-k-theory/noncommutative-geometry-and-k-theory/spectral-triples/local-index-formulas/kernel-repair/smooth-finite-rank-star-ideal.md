# The two-sided smooth finite-rank star ideal

Let $X:H_\infty\to H_\infty$ have a formal adjoint $X^*$ on $H_\infty$, meaning $\langle X\xi,\eta\rangle=\langle\xi,X^*\eta\rangle$ there. For $u,v\in H_\infty$,

$$X\theta_{u,v}=\theta_{Xu,v}, \theta_{u,v}X=\theta_{u,X^*v}, \theta_{u,v}^*=\theta_{v,u}.$$

The right-hand operators give bounded extensions whenever the left side is initially defined only on $H_\infty$. Thus $\mathcal F_\infty$ is a two-sided star ideal relative to an involutive differential calculus preserving this domain. Its operators map every nonnegative Sobolev level boundedly into every other nonnegative level.

## Proof sketch

Evaluate the three formulas using the formal-adjoint identity and the conjugate-first inner product convention. The resulting ket and bra remain smooth. The graph norm of the smooth ket controls any output level, and Cauchy–Schwarz at level zero controls any nonnegative input level. This proves the smoothing bounds directly; it does not compose through an undefined negative level.

## Depends on

- [Finite-rank operators with smooth ket and bra](smooth-finite-rank-operators.md)
- [A generalized differential algebra of order two](../differential-calculus/generalized-differential-algebra.md)

## Proof depends on

- [The smooth domain of a spectral operator](../differential-calculus/spectral-smooth-domain.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Surveys in Noncommutative Geometry, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Definition 4.15 with its domain footnote, p.96; section 6.1 smoothing repair, pp.106–107.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, author edition dated 12 February 2009 — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Rank-one operators and adjoints in Theorem 6.7, p.137.
