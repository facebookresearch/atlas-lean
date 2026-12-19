# Compact symmetric restriction to an eigenvector complement

**Lemma (Teschl, §5.2, (5.41) and the discussion that follows, p. 151).** Let $H_0$ be a complex inner-product space, not necessarily complete, with inner product conjugate-linear in the first variable. Let $A:H_0\to H_0$ be a compact symmetric linear operator. Here compactness means that the images of any bounded sequence have a subsequence converging in $H_0$, and symmetry means $\langle v,Aw\rangle=\langle Av,w\rangle$ for all $v,w\in H_0$. Given a finite orthonormal family $u_1,\ldots,u_m$ of eigenvectors with $Au_j=\alpha_j u_j$, set

$$M=\{x\in H_0:\langle u_j,x\rangle=0\text{ for }1\le j\le m\}.$$

Then $M$ is a closed linear subspace, $A(M)\subseteq M$, and the restriction $A|_M:M\to M$ is compact and symmetric for the inherited inner product.

**Proof.** Each map $x\mapsto\langle u_j,x\rangle$ is linear and continuous by Cauchy–Schwarz, so the intersection of its kernels is a closed linear subspace. For $x\in M$ and each $j$,

$$\langle u_j,Ax\rangle=\langle Au_j,x\rangle=\overline{\alpha_j}\langle u_j,x\rangle=0.$$

Thus $Ax\in M$, and the symmetry identity for $A$ gives the same identity for the restriction. A sequence bounded in $M$ is bounded in $H_0$ because the norm is inherited. By compactness of $A$, a subsequence of its images converges in $H_0$. Every image lies in $M$, so closedness puts the limit in $M$, and convergence in the inherited norm gives compactness of the restriction.

## Depends on

- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=162), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.2: inner-product convention (5.19), p. 146; Cauchy–Schwarz (Theorem 5.2), p. 147; symmetry (5.36), p. 149; definition of compactness following (5.40), p. 150; the invariant complement (5.41) and the subsequent restriction and iteration argument, p. 151.
