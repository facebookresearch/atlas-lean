# Common separated boundary angles range over the closed spectral gaps

For the regular real periodic equation, enumerate the eigenvalues with the same separated angle $\alpha$ at both ends in increasing order as $\lambda_0(\alpha),\lambda_1(\alpha),\ldots$ for $0<\alpha<\pi$. For the two Dirichlet conditions ($\alpha=0$), start the list at $\lambda_1(0)$. Using the ordered band edges $E_k$, the ranges are

$$\{\lambda_0(\alpha):0<\alpha<\pi\}=(-\infty,E_0],\qquad \{\lambda_j(\alpha):0\le\alpha<\pi\}=[E_{2j-1},E_{2j}]\quad(j\ge1).$$

Thus every chosen angle has its indexed eigenvalue in the indicated closed gap. When the gap collapses, the value is its common endpoint for all angles. These are statements about ranges; no unique angle is assigned to an energy in an open gap.

## Depends on

- [Alternating pairs of periodic and antiperiodic edges order the closed bands](ordering-of-the-two-spectra-and-the-closed-bands.md)
- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Continuous map between topological spaces](../../../../../Topology/topological-spaces/continuous-map.md)

## Proof depends on

- [Alternating pairs of periodic and antiperiodic edges order the closed bands](ordering-of-the-two-spectra-and-the-closed-bands.md): use the consecutive endpoints of each gap. At a collapsed gap the period matrix is the signed identity, so every initial boundary line returns to itself.
- [Fundamental matrix of a linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): a nonzero solution satisfies the common separated boundary line precisely when its state spans an invariant real line of the period matrix. In a gap the two multiplier lines describe those boundary slopes, including the vertical slope in projective coordinates.

## Expansion

Attach the gap-by-gap traversal and endpoint limits of the two Weyl slopes, using their possible poles and opposite monotonicities from Lemmas 5.34–5.35 as in the proof on pp. 181–182.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=188), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.36 and proof, pp. 181–182, with (5.131)–(5.134) on pp. 180–181.
