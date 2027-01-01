# Locating a point on a flat torus from one heat record

On a known Euclidean flat two-torus $X=\mathbb R^2/\Gamma$, apply a unit point impulse at time zero. A single receiver records its temperature at known times $t_j\to\infty$. Use the heat kernel relative to probability Haar measure and unit diffusivity; for ordinary area measure multiply the record by the known area, and for known diffusivity $\kappa$ replace time by $\kappa t$. Write $w\in X$ for the source displacement relative to the receiver. Two displacements have the same record **if and only if** an orthogonal transformation preserving $\Gamma$ sends one to the other modulo $\Gamma$. In particular inversion $w\mapsto-w$ is always invisible. The measurement is a point-to-point heat kernel, not the operator trace, which is independent of the displacement.

There is a finite spectral window for this identification. In the angular dual lattice take a reduced basis $u,v$ and put

$$A=|u|^2,\qquad B=|v|^2,\qquad d=u\cdot v,\qquad 0<A\le B,\quad 0\le 2d\le A.$$

The record determines the **shell sums** $S_q(w)=\sum_{|k|^2=q} e^{ik\cdot w}$, where $k$ ranges over angular dual frequencies. Sums for $q\le4B-A$ suffice for recovery up to the stated symmetry. When $A<B$, $2d=A$ and $u\cdot w=\pi\bmod 2\pi$, the shell at exactly $4B-A$ is necessary in general: two inequivalent points can agree on **all** smaller shells. Thus no cutoff of the form $cB$ with $c<4$ works uniformly over all lattice shapes. This is exact identifiability; no stability in noisy late-time temperatures is assumed.

## Depends on

- [Dual lattice](../../../ComputerScience/cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/dual-lattice.md): the angular dual $\Lambda$ is $2\pi$ times the integer-pairing dual: $k\cdot\gamma\in2\pi\mathbb Z$ for every $\gamma\in\Gamma$.
- [Heat evolution for a nonpositive self-adjoint operator](../../partial-differential-equations/parabolic-equations/weak-solutions-of-parabolic-equations/strongly-continuous-semigroups-and-mild-solution/spectral-heat-evolution.md): the heat evolution of the torus Laplacian with unit diffusivity, whose kernel is the observed record.
- [The flat two-torus of a planar lattice](flat-two-torus-of-a-planar-lattice.md): $X$, its probability Haar measure and the characters $e^{ik\cdot z}$, $k\in\Lambda$.
- [Point mass on a measurable set](../../../MeasureTheory/measures/measures-and-countable-additivity/measures/dirac-measure.md): the unit point impulse.

## Proof depends on

- [Heat kernel of a flat two-torus as a lattice sum](heat-kernel-of-a-flat-two-torus-as-a-lattice-sum.md): the record at time $t$ is $K_t(w)=\sum_qe^{-tq}S_q(w)$, the solution of the heat equation tending to the point mass at $w$.
- [Finite set Of le](../../../NumberTheory/diophantine-approximation/uniform-distribution-metric/first-and-last-minima-of-euclidean-lattices/finite-set-of-le.md): each shell $\{k\in\Lambda:|k|^2=q\}$ is finite, so $S_q(w)$ is a finite sum, and the set of shell values $q$ is locally finite.
- [Late-time values determine the coefficients of an exponential sum](late-time-values-determine-the-coefficients-of-an-exponential-sum.md): with $c_q=S_q(w)$, $|c_q|\le\#\{|k|^2=q\}$, the record along $t_j\to\infty$ determines every shell sum.
- [Lagrange reduction of a planar lattice and the bound on its rows](lagrange-reduction-of-a-planar-lattice.md): the reduced basis $u,v$ of $\Lambda$, and the shells below $4B-A$ contain only the rows $|n|\le1$.
- [Orthogonal symmetries of a planar lattice and of its angular dual](orthogonal-symmetries-of-a-planar-lattice-and-its-dual.md): a symmetry found in the dual lattice is an orthogonal map preserving $\Gamma$, and such a map permutes every shell.

## Expansion

- Check the angular dual lattice and the lattice Fourier expansion against Victor Ivrii, *Partial Differential Equations*, Appendix 4.B, Definition 4.B.3 and (4.B.6)–(4.B.9), printed p. 171.

## Sources

- Victor Ivrii, [*Partial Differential Equations*](https://www.math.toronto.edu/ivrii/PDE-textbook/PDE-textbook.pdf#page=181), University of Toronto APM346, snapshot of 7 June 2021 (PDF © 2026, read 11 December 2026), Appendix 4.B, Definition 4.B.3 and (4.B.6)–(4.B.9), printed p. 171, for the angular dual lattice and lattice Fourier expansion. The main result is derived here.
