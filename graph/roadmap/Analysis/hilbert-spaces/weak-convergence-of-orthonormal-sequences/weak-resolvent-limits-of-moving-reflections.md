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

## Proof depends on

- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md)
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md)

## Expansion

A good expansion links:

- a page defining the resolvent $(A-zI)^{-1}$ of a self-adjoint operator at a nonreal $z$;
- a page defining convergence of bounded operators in the weak operator topology;
- a page for the resolvent of a bounded self-adjoint involution $U$: $(U-zI)^{-1}=(U+zI)/(1-z^2)$ for $z^2\ne1$;
- a page showing that the reflections $A_n$ tend to $0$ in the weak operator topology, in the spirit of [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md);
- a page showing that a nonzero scalar operator is not the resolvent of a self-adjoint operator at a nonreal point;
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/adjoints-projections-and-block-operators/hilbert-adjoint-operator.md), for the self-adjointness of $A_n$.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), AMS Graduate Studies in Mathematics 157 (2014). The setting of the page, resolvents of self-adjoint operators at a nonreal parameter and their weak and strong operator limits, is that of §6.6, Lemma 6.37, printed p. 181, whose hypothesis that the weak limit is the resolvent of a self-adjoint operator at the same parameter fails here. The fact that an orthonormal sequence tends weakly to $0$ is the example following (1.49) in §1.6, p. 55.

The main result is derived here.
