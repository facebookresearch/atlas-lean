# Spectral theorem for regular Sturm–Liouville problems

Let $L$ be the regular Sturm–Liouville operator on a finite interval $[a,b]$, with separated boundary conditions and weight $r$. Its eigenvalues form a countably infinite, discrete set of real numbers with no finite accumulation point. For each eigenvalue the corresponding eigenspace has dimension one. There are real-valued eigenfunctions $u_0,u_1,\ldots$, one for each eigenvalue, with $\langle u_m,u_n\rangle_r=1$ if $m=n$ and $0$ otherwise.

They form a basis in the following sense. For $f\in H_0=C([a,b],\mathbb C)$, set

$$
S_N f=\sum_{n=0}^N \langle u_n,f\rangle_r u_n.
$$

Then $\|S_N f-f\|_r\to0$ for every $f\in H_0$. For $f\in D(L)$ the convergence to $f$ is also uniform on $[a,b]$.

## Depends on

- [Regular Sturm–Liouville operator with separated boundary conditions](separated-boundary-operator.md)
- [Eigenspace of a linear map](../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/eigenspace.md) — the eigenspace notion
- [Uniform limits of continuous functions are continuous](../../../../Topology/uniform-spaces/uniform-limit-theorem.md) — uniform convergence

## Proof depends on

- [Eigenvalues as zeros of the boundary Wronskian](zeros-of-the-boundary-wronskian.md)
- [Green kernel of the regular Sturm–Liouville resolvent](green-kernel-resolvent.md)
- [Compactness of the regular Sturm–Liouville resolvent](compactness-of-the-resolvent.md)
- [Boundary Wronskian of a separated Sturm–Liouville problem](boundary-wronskian.md)
- [Cauchy–Schwarz inequality in an inner product space](../../../hilbert-spaces/inner-product-spaces-and-their-completions/cauchy-schwarz.md)
- [Linear map](../../../../Algebra/modules/linear-map.md)
- [Compact subset](../../../../Topology/compactness/compact-subsets/compact-subset.md)
- [Closure of a subset](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md)

## Expansion

- Prove that a [linear](../../../../Algebra/modules/linear-map.md) operator $A$ on an inner product space $H_0$ that maps bounded sets to sets with [compact](../../../../Topology/compactness/compact-subsets/compact-subset.md) [closure](../../../../Topology/topological-spaces/open-and-closed-sets/closure-of-subset.md) and satisfies $\langle g,Af\rangle=\langle Ag,f\rangle$ has real eigenvalues, accumulating only at $0$, with an orthonormal family of eigenvectors $u_j$ (Teschl, 2012, §5.2, Theorem 5.6, pp. 151–152).
- Prove that for such $A$ every $f\in\operatorname{Ran}(A)$ satisfies $f=\sum_j\langle u_j,f\rangle u_j$ (Teschl, 2012, §5.2, Theorem 5.6, pp. 151–152).
- Prove that for such $A$ with $\operatorname{Ran}(A)$ dense, the $u_j$ form an orthonormal basis of $H_0$ (Teschl, 2012, §5.2, Theorem 5.6, pp. 151–152).
- Prove that $C_c^2((a,b),\mathbb C)$ is dense in $H_0$ for the weighted norm (Teschl, 2012, §5.4, Lemma 5.8, p. 156).
- Prove that $\sum_j|\langle u_j,G_\lambda(x,\cdot)\rangle_r|^2\le\int_a^b|G_\lambda(x,t)|^2r(t)\,dt$ for every $x\in[a,b]$ and every orthonormal family $(u_j)$ (Teschl, 2012, §5.4, proof of Theorem 5.11, p. 161).

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS, Graduate Studies in Mathematics 140, author-hosted version, §5.2, (5.32)–(5.34), p. 149; §5.4, Theorem 5.11 and (5.70), pp. 160–161.

## Related topics

- [Spectral theorem for compact self-adjoint operators (range decomposition form)](../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/spectral-theorem-range-decomposition.md) — the complete Hilbert-space version
- [Maximum principle as a sequence in infinite dimension](../../../operator-theory/spectral-theory/spectral-theorem-for-compact-self-adjoint-operat/exists-ordered-eigenvalue-sequence.md)
- [Spectral decomposition of the Dirichlet Green's operator](../../green-s-operator-of-the-dirichlet-laplacian-on-0/greens-operator-eigendecomposition.md)
- [Dirichlet eigenvalues of $-y'' = \lambda y$ on $(0, \pi)$](../../dirichlet-eigenvalues-eq-nat-sq.md)
