# An extremal eigenvalue for a compact symmetric operator before completion

Let $H_0$ be a nonzero complex inner-product space. Its inner product is conjugate-linear in the first variable, linear in the second, and induces the norm $\|x\|=\sqrt{\langle x,x\rangle}$; this norm need not be complete. Let $A:H_0\to H_0$ be a linear map defined everywhere. Suppose $A$ is symmetric, meaning $\langle v,Aw\rangle=\langle Av,w\rangle$ for all $v,w$, and compact: for every bounded sequence $(x_n)$ in $H_0$, some subsequence of $(Ax_n)$ converges in norm to a point of $H_0$. Then there are a unit vector $u\in H_0$ and a real $\alpha$ with

$$Au=\alpha u,\qquad |\alpha|=\|A\|.$$

Compactness refers to limits in the given space. Completeness of $H_0$ is not required.

For $a=\|A\|>0$ take unit $x_n$ with $\|Ax_n\|\to a$; compactness applied to the bounded sequence $Ax_n$ gives a subsequence for which $A^2x_n$ converges in $H_0$. Symmetry gives $\langle x_n,A^2x_n\rangle=\|Ax_n\|^2$. Expanding the square and using $\|A^2x_n\|\le a^2$ yields $\|(A^2-a^2I)x_n\|^2\le 2a^2(a^2-\|Ax_n\|^2)$. Hence $x_n$ converges along the selected subsequence to a unit $u$ with $A^2u=a^2u$. If $(A-aI)u=0$, then $u$ is a $+a$ eigenvector. Otherwise $(A-aI)u$ is nonzero and is killed by $A+aI$; normalize it to obtain an eigenvector for $-a$. For $A=0$ any unit vector suffices.

## Depends on

- [Eigenvector of a linear map](../../../../../LinearAlgebra/eigenvalues-and-canonical-forms/eigenvalues-and-eigenspaces/eigenvalues-and-eigenvectors/has-eigenvector.md)
- [Bounded linear operator between normed spaces, and its operator norm](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-linear-operator.md)

## Proof depends on


- [A map between seminormed spaces is linear and continuous if and only if it is linear and bounded](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-iff-continuous.md): once boundedness is known, (5.40) gives continuity of $A$.
- [The operator norm is submultiplicative](../../../bounded-operators/operator-norms-open-mapping-uniform-boundedness/operator-norm-submultiplicative.md): for a unit vector $x$, $\|A^2x\|\le\|A\|^2$, the bound used in the squared-residual estimate on p. 150.
- [Squared residual for the square of a symmetric operator](symmetric-square-residual-identity.md)

## Expansion

Attach a proof that an everywhere-defined compact linear operator on a possibly incomplete inner-product space is bounded, with compactness understood as subsequential norm convergence in the given space. Teschl states this implication in §5.2, p. 150, and poses its proof in Problem 5.9, p. 152.

## Related topics

- [A nonzero compact self-adjoint operator has a real eigenvalue of modulus equal to its norm, with a unit eigenvector](../exists-unit-eigenvector-real-eigenvalue.md): the complete-space version treats real and complex Hilbert spaces and uses a self-adjoint operator.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf#page=161), author-hosted preliminary version, AMS Graduate Studies in Mathematics 140, §5.2, inner-product convention (5.19)–(5.20), p. 146; symmetry and reality of eigenvalues in (5.36)–(5.38) and Theorem 5.4, p. 149; compactness, Theorem 5.5 and proof, p. 150. For the squared-norm expansion see [pinned Mathlib](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Analysis/InnerProductSpace/Basic.lean#L429 "norm_sub_sq").
