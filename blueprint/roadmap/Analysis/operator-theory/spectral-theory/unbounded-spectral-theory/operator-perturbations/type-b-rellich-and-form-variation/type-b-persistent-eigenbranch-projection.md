# A global type(B) eigenvalue branch has a persistent finite-rank projection

Under the hypotheses of global type(B) eigenvalue continuation, let $\lambda$ be one of the global scalar branches on $I$. There is a unique family of projection germs along $I$ which have the following properties. They give an operator-norm holomorphic projection $P_\lambda$ on a complex neighborhood of $I$ on which $\lambda$ extends, have constant positive finite rank, and satisfy
$P_\lambda(z)H\subset D(A(z))$ and $A(z)P_\lambda(z)=\lambda(z)P_\lambda(z)$.
The projections are orthogonal for real parameters. At each $x\in I$, for all sufficiently close real $y\ne x$, $P_\lambda(y)$ is the full orthogonal projection onto $\ker(A(y)-\lambda(y)I)$. At $x$ itself its range is the part of that eigenspace whose local eigenvalue germs equal the germ of $\lambda$. The rank counts identical germs, not all eigenvalues that happen to have the same value at $x$.

## Proof sketch

At $x$, take the finite cluster of $\lambda(x)$ and a local Rellich eigenframe on a symmetric disc. Sum the branch projections for the indices whose eigenvalue germs equal $\lambda$. Equivalently, the local frame gives the holomorphic operator
$u\mapsto\sum_j\phi_j(z)\langle\phi_j(\bar z),u\rangle$, with conjugate-linearity in the first variable and the sum over those indices. Its range lies in the span of the selected complex eigenvectors. On the real axis it is the corresponding orthogonal projection; idempotence and the rank follow from the local frame and continuation. After shrinking the disc, a different eigenvalue germ cannot meet $\lambda$ at a nearby real point other than the center. Thus the projection is the full eigenspace projection on the punctured real neighborhood, independently of the local frame. These identifications prove uniqueness and agreement on overlaps by the identity principle. Discs centered on $I$ glue: the intersection of two overlapping discs meets $I$ in an open real interval. Local rank constancy and connectedness give a single rank on $I$.

## Depends on

- [Associated operator families of type(B)](../form-holomorphic-families/holomorphic-operator-family-type-b.md)
- [Holomorphic bounded-operator families](../bounded-holomorphy-and-graph-models/bounded-holomorphic-operator-family.md)
- [Every type(B) eigenvalue germ continues along the whole real interval](type-b-global-eigenvalue-continuation.md)

## Proof depends on

- [A semibounded self-adjoint operator with compact resolvent has a complete eigenspace decomposition](compact-resolvent-eigenspace-decomposition.md)
- [Compact resolvent is constant in a type(B) family](../form-perturbation-applications/type-b-compact-resolvent-constancy.md)
- [Self-adjoint representation of a closed semibounded form](../../self-adjoint-perturbation/semibounded-form-representation.md)
- [The Riesz spectral projection on a resolvent circle](../riesz-projections-and-eigenvalue-variation/riesz-spectral-projection.md)
- [The Riesz projection separates the operator spectra](../riesz-projections-and-eigenvalue-variation/riesz-spectral-decomposition.md)
- [Finite type(B) spectral clusters have form-valued analytic eigenframes](type-b-form-valued-rellich-eigenpairs.md)
- [Analytic branch projections sum to the full eigenspace projection at a crossing](../rellich-eigenvalue-crossings/rellich-branch-projections-at-crossings.md)
- [A function holomorphic on a closed disc is the sum of its Cauchy power series](../../../../../complex-analysis/cauchy-theory/cauchy-integral-theorem-and-formula/differentiable-on-has-f-power-series-on-ball.md)

## Sources

- Tosio Kato, [Perturbation Theory for Linear Operators](https://webhomes.maths.ed.ac.uk/~v1ranick/papers/kato1.pdf), corrected second edition, Springer, 1995 reprint, II §§6.1–6.2, pp.120–122, for analytic eigenprojections and persistent degeneracy; VII §3.2, p.387, and VII §3.5, pp.392–393, for continuation of eigenvalues and their projections; VII Remark 4.22, p.408, for the type(B) case.
