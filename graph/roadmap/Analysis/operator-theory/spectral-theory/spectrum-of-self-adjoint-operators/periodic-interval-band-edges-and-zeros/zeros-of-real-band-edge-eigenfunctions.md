# Nodal counts of real periodic and antiperiodic edge eigenfunctions

For a regular real $\ell$-periodic Sturm–Liouville equation, the lowest periodic eigenvalue $E_0$ is simple and its nonzero real eigenfunctions have no zeros. For $j\ge1$, a nonzero **real** antiperiodic eigenfunction at either $E_{4j-3}$ or $E_{4j-2}$ has exactly $2j-1$ zeros on $[0,\ell)$. A nonzero real periodic eigenfunction at either $E_{4j-1}$ or $E_{4j}$ has exactly $2j$ zeros there. Here the $E_k$ are the ordered edges with repetitions at closed gaps. The half-open interval counts the common endpoint of a period only once.

## Depends on

- [Coupled and equal-angle separated conditions over one period](endpoint-conditions-over-one-coefficient-period.md)
- [Continuous differentiability on a set](../../../../calculus-in-normed-spaces/smooth-maps/continuous-differentiability-on-a-set.md)
- [Fréchet derivative at a point](../../../../calculus-in-normed-spaces/frechet-derivatives/derivative-at-a-point.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)

## Proof depends on

- [Fundamental matrix of a linear system](../../../../ordinary-differential-equations/linear-systems-and-fundamental-matrices/fundamental-matrix-linear-system.md): a nonzero real solution cannot have both value and derivative zero. Its zeros are simple and reverse its sign. On one period the periodic sign gives even parity and the antiperiodic sign gives odd parity, with an endpoint zero counted once.
- [Alternating pairs of periodic and antiperiodic edges order the closed bands](ordering-of-the-two-spectra-and-the-closed-bands.md): the coupled boundary type is determined by the indexed pair of edges.
- [Common separated boundary angles range over the closed spectral gaps](equal-angle-separated-eigenvalues-in-the-gaps.md): the Dirichlet value lies in $[E_{2j-1},E_{2j}]$. In particular $E_0<E_1\le\lambda_1(0)$; a two-dimensional periodic eigenspace at $E_0$ would contain a nonzero solution vanishing at both ends, contradicting that inequality.

## Expansion

Attach a nodal-count comparison that respects $E_{2j-1}\le\lambda_j(0)\le E_{2j}$ and includes collapsed gaps. Do not use the reversed Dirichlet inequality or assume that the two gap endpoints are distinct in the proof printed on p. 183.

## Related topics

- [Sturm separation theorem](../../../../ordinary-differential-equations/sturm-separation.md): separation of independent solutions at one energy is different from the comparison between edge and Dirichlet energies required here.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=194), AMS GSM 140, §5.6, Theorem 5.37, p. 183, for simplicity at the bottom and the periodic/antiperiodic zero counts on $[0,\ell)$. The proof states the parity observation; its justification is posed as an exercise in the proof on p. 183. For the actual placement of the Dirichlet eigenvalues, including collapsed gaps, see Theorem 5.36, pp. 181–182; the bracketing chain in the printed proof of Theorem 5.37 is not valid in that generality. The real-solution convention is in §5.5, p. 167.
