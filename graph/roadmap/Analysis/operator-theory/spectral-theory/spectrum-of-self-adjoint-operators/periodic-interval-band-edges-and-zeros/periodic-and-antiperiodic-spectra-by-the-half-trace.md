# The one-period spectra are discrete and selected by the two half-trace levels

For the regular periodic and antiperiodic Sturm–Liouville problems on $[0,\ell]$, let $M(E)$ send the initial state $(u(0),p(0)u^{\prime}(0))$ to the state at $\ell$ and put $\Delta(E)=\operatorname{tr}M(E)/2$. For $\sigma=1$ and $-1$ respectively,

$$\operatorname{spec}(L_\sigma)=\{E\in\mathbb R:\Delta(E)=\sigma\}.$$

Each spectrum consists of real eigenvalues without finite accumulation. At such a value the eigenvalue is simple if the $\sigma$-eigenspace of $M(E)$ has dimension one, and double if it has dimension two. The repeated root of the multiplier polynomial does not by itself distinguish these cases.

## Depends on

- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Characteristic roots of a planar linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-char-root.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): solution uniqueness identifies eigenfunctions with nonzero initial states in the required monodromy eigenspace.
- [Liouville's formula for the principal matrix solution](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-liouville-det.md): the first-order state system has zero trace, so the period matrix has determinant one.
- [The spectrum of a real 2 × 2 matrix is its set of characteristic roots](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/mem-spectrum-iff-is-char-root.md): its characteristic polynomial is $z^2-2\Delta(E)z+1$ at real $E$. The sign $\sigma$ is a root exactly at $\Delta(E)=\sigma$.

## Expansion

Attach the symmetric-operator and compact-resolvent arguments for the coupled periodic and antiperiodic domains invoked in Theorem 5.28 and assigned in Problem 5.33.

## Related topics

- [Floquet monodromy matrix and discriminant of a one-dimensional periodic Schrödinger equation](../../../../../Physics/quantum-mechanics/electronic-models-in-solids/bloch-and-floquet-band-theory/periodic-schrodinger-floquet-monodromy.md): the Schrödinger monodromy convention uses the full trace, not this half-trace, and does not enumerate the weighted interval spectra.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=188), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.28 and following multiplicity observation, p. 177, (5.112)–(5.114), (5.120)–(5.121); Problem 5.33, p. 183.
