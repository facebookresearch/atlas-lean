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
- [Common separated boundary angles range over the closed spectral gaps](equal-angle-separated-eigenvalues-in-the-gaps.md): use the Dirichlet angle to bracket the edge counts by comparison with successive Dirichlet modes. For simplicity at the bottom, two independent periodic eigenfunctions would have a nonzero linear combination vanishing at zero and hence at the other endpoint, although the first Dirichlet eigenvalue lies above the bottom edge.

## Expansion

Attach the Dirichlet oscillation count and Sturm comparison bounds used on p. 183 to pass from the edge locations and parity to the exact nodal counts.

## Related topics

- [Sturm separation theorem](../../../../ordinary-differential-equations/sturm-separation.md): separation of independent solutions at one energy is different from the comparison between edge and Dirichlet energies required here.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=188), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.6, Theorem 5.37 and proof, p. 183, using Theorems 5.18, 5.20 and 5.36; real-solution convention for oscillation in §5.5, p. 167.
