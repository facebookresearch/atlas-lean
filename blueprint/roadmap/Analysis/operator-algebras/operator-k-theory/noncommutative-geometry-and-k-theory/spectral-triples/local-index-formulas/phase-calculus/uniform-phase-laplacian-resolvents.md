# Uniform weighted resolvents of the phase Laplacians

For the phase datum, assume $\Delta\ge mI$ with $m>0$, let $0\le\beta\le1$, and choose a fixed vertical contour $\operatorname{Re}\lambda=c$ with $0<c<\min(m,1)$. For $0\le\gamma\le1$ and $|\lambda|\ge1$,

$$\|\Delta^{\gamma\beta}(\lambda-\Delta^\beta)^{-1}\|_{H^s\to H^s}\le C|\lambda|^{-1+\gamma}$$

for every real $s$, with one $C$ independent of $s,\beta,\gamma,\lambda$. The weighted composition is its bounded spectral extension. At $\beta=0$ the Laplacian is $I$ and the same estimate holds.

## Proof sketch

Write $y=x^\beta$ in the spectral multiplier. It is at least $\min(m,1)$, and along the chosen contour $|\lambda-y|$ is bounded below by a fixed multiple of $|\lambda|+y$. The scalar bound $y^\gamma/(|\lambda|+y)\le |\lambda|^{\gamma-1}$, up to a uniform constant, holds for all $0\le\gamma\le1$. Apply spectral norm calculus; commuting with the scale shifts makes the bound independent of the level. The identity endpoint has the stronger unweighted resolvent decay.

## Depends on

- [The full Hilbert scale of an invertible spectral operator](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/invertible-spectral-hilbert-scale.md)
- [The spectral phase operator family](phase-dirac-operator-family.md)

## Proof depends on

- [The bounded measurable spectral star representation](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/bounded-borel-functional-calculus.md)
- [The spectral-integral norm identity](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/spectral-integral-norm-identity.md)
- [Unitary spectral power shifts between scale levels](../../../../../../operator-theory/spectral-theory/unbounded-spectral-theory/full-spectral-hilbert-scales/spectral-scale-power-shift.md)

## Sources

- Nigel Higson, The Residue Index Theorem of Connes and Moscovici, Clay Mathematics Proceedings 6, AMS/CMI, 2006, 71–126 — [source edition](https://www.claymath.org/library/proceedings/cmip06.pdf), Resolvent estimates in Remark 4.13 and the phase computation, pp.95,114–115; the uniform beta form is the direct scalar spectral bound.
- Gerald Teschl, Mathematical Methods in Quantum Mechanics: With Applications to Schrödinger Operators, Graduate Studies in Mathematics 99, AMS, 2009, checked author edition — [source edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe.pdf), Theorem 3.1, pp.90–91.
