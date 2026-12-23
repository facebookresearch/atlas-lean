# Locating a point on a flat torus from one heat record

On a known Euclidean flat two-torus $X=\mathbb R^2/\Gamma$, apply a unit point impulse at time zero. A single receiver records its temperature at known times $t_j\to\infty$. Use the heat kernel relative to probability Haar measure and unit diffusivity; for ordinary area measure multiply the record by the known area, and for known diffusivity $\kappa$ replace time by $\kappa t$. Write $w\in X$ for the source displacement relative to the receiver. Two displacements have the same record **if and only if** an orthogonal transformation preserving $\Gamma$ sends one to the other modulo $\Gamma$. In particular inversion $w\mapsto-w$ is always invisible. The measurement is a point-to-point heat kernel, not the operator trace, which is independent of the displacement.

There is a finite spectral window for this identification. In the angular dual lattice take a reduced basis $u,v$ and put

$$A=|u|^2,\qquad B=|v|^2,\qquad d=u\cdot v,\qquad 0<A\le B,\quad 0\le 2d\le A.$$

The record determines the **shell sums** $S_q(w)=\sum_{|k|^2=q} e^{ik\cdot w}$, where $k$ ranges over angular dual frequencies. Sums for $q\le4B-A$ suffice for recovery up to the stated symmetry. When $A<B$, $2d=A$ and $u\cdot w=\pi\bmod 2\pi$, the shell at exactly $4B-A$ is necessary in general: two inequivalent points can agree on **all** smaller shells. Thus no cutoff of the form $cB$ with $c<4$ works uniformly over all lattice shapes. This is exact identifiability; no stability in noisy late-time temperatures is assumed.

## Depends on

- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the angular dual $\Lambda$ is $2\pi$ times the integer-pairing dual: $k\cdot\gamma\in2\pi\mathbb Z$ for every $\gamma\in\Gamma$.
- [Heat evolution for a nonpositive self-adjoint operator](../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/spectral-heat-evolution.md): the heat evolution of the torus Laplacian with unit diffusivity, whose kernel is the observed record.

## Proof depends on

- [Fourier coefficients of a Fourier monomial on the 2-torus](../../harmonic-analysis/fourier-series/brezis-gallou-t-inequality-on-the-two-dimensiona/fourier-coefficients-and-the-lowest-shell-witnes/m-fourier-coeff-monomial.md): orthonormality of the characters; after the change to lattice coordinates it gives the point impulse at $w$ unit-modulus Fourier coefficients.

## Expansion

A good expansion links:

- Completeness in $L^2(X)$ of the characters $z\mapsto e^{ik\cdot z}$, $k\in\Lambda$, of a flat two-torus (Ivrii, Appendix 4.B, (4.B.6)–(4.B.9), printed p. 171).
- The heat kernel of a flat two-torus relative to probability Haar measure as the lattice sum $\sum_{k\in\Lambda}e^{-t|k|^2}e^{ik\cdot z}$.
- Recovery of the coefficients of a sum $\sum_q c_qe^{-tq}$ over a known locally finite set of exponents from its values along times tending to infinity.
- Lagrange reduction of a planar lattice: a reduced basis exists, and $|mu+nv|^2=A(m+nd/A)^2+n^2(B-d^2/A)$ bounds the rows $|n|\ge2$ below by $4B-A$.
- Lattice symmetries: an integral invertible change of basis of $\Lambda$ preserving its Gram matrix is an orthogonal map preserving $\Lambda$, and an orthogonal map preserves $\Lambda$ exactly when it preserves $\Gamma$.
- A page defining the flat torus $\mathbb R^2/\Gamma$ of a full-rank lattice $\Gamma$.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=181), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Definition 4.B.3 and (4.B.6)–(4.B.9), printed p. 171, for the angular dual lattice and lattice Fourier expansion. The main result is derived here.
