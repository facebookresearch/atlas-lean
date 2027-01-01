# Moving reflections with a weak limit that is not a resolvent

In $H=\ell^2(\mathbb Z;\mathbb C)$ let $A_n e_k=e_{n-k}$ on the standard basis, for $n=1,2,\ldots$. Each $A_n$ is a bounded self-adjoint involution. For every $z\in\mathbb C\setminus\mathbb R$, its resolvents converge in the weak operator topology to a scalar operator:

$$
(A_n-zI)^{-1}\ \longrightarrow\ B(z)=\frac{z}{1-z^2}I.
$$

Yet this limit is not the resolvent at $z$ of any self-adjoint operator on $H$. In fact the strong error on every vector is constant in $n$:

$$
\|((A_n-zI)^{-1}-B(z))x\|=\frac{\|x\|}{|1-z^2|}.
$$

Thus even weak convergence of all the nonreal resolvents does not by itself give a self-adjoint operator as a limit.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [Strong operator convergence characterized by weak operator convergence](../../operator-theory/bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md)
- [First resolvent identity for a closed operator](../../operator-theory/spectral-theory/partial-hilbert-operators/first-resolvent-identity-for-a-closed-operator.md): the resolvent $(A-zI)^{-1}$.
- [Testing weak operator convergence against two vectors](../../operator-theory/bounded-operators/weak-operator-convergence-by-matrix-coefficients/testing-weak-operator-convergence-against-two-ve.md): convergence in the weak operator topology.

## Proof depends on

- [The reflections $e_k\mapsto e_{n-k}$ of $\ell^2(\mathbb Z)$ tend to $0$ in the weak operator topology](reflections-of-l2-z-tend-weakly-to-zero.md): the $A_n$ are unitary self-adjoint involutions with $A_n\to0$ weakly.
- [Exact gap pollution for Ritz values of a self-adjoint involution](../../operator-theory/eigenvalue-inequalities/ritz-pollution-for-a-self-adjoint-involution.md): the inverse formula for a self-adjoint involution.
- [A scalar operator $cI$ is the resolvent at $z$ of a self-adjoint operator exactly when $c\ne0$ and $z+1/c$ is real](../../operator-theory/symmetric-and-closed-unbounded-operators/scalar-resolvents-of-self-adjoint-operators.md): the criterion for a scalar resolvent.

## Expansion

- Check the setting against Gerald Teschl, *Mathematical Methods in Quantum Mechanics*, 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §6.6, Lemma 6.37, printed p. 181, and §1.6, the example following (1.49), p. 55.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), AMS Graduate Studies in Mathematics 157 (2014). The setting of the page, resolvents of self-adjoint operators at a nonreal parameter and their weak and strong operator limits, is that of §6.6, Lemma 6.37, printed p. 181, whose hypothesis that the weak limit is the resolvent of a self-adjoint operator at the same parameter fails here. The fact that an orthonormal sequence tends weakly to $0$ is the example following (1.49) in §1.6, p. 55.

The main result is derived here.
