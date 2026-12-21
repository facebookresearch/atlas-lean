# Failure at an atom for diagonal matrices

In $\mathbb C^2$ take $A_n=\operatorname{diag}(1/n,-1/n)$ for integers $n\ge1$. These self-adjoint matrices converge to $A=0$ in operator norm. For every $n$ their two spectral projections at the cut $0$ are

$$P_{A_n}((-\infty,0))=P_{A_n}((-\infty,0])=\operatorname{diag}(0,1).$$

In contrast $P_A((-\infty,0))=0$ and $P_A((-\infty,0])=I$. Neither sequence converges strongly to the corresponding spectral projection of $A$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../densely-defined-hilbert-operators-and-adjoints.md)
- [Projection-valued measures on a Hilbert space](../../spectral-measures-and-integrals/projection-valued-measures.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)
- [Eigenspace of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md)
- [Strong operator convergence characterized by weak operator convergence](../../../bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): strong convergence means $B_nx\to Bx$ for every $x$.

## Proof depends on

- [Spectral integration against a projection-valued measure](../../spectral-measures-and-integrals/spectral-integration-against-a-pvm.md): integrate the two indicators on the diagonal eigenspaces, as in the matrix example (3.6).

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=194), 2nd ed., AMS Graduate Studies in Mathematics 157, §6.6, example (6.55)–(6.56), pp. 182–183; §3.1, matrix spectral projections (3.6), p. 100.
