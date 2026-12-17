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

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md): for a possibly unbounded self-adjoint $A$, the resolvent $(A-zI)^{-1}$ on $H$ takes values in $D(A)$ and has range all of $D(A)$.

## Proof depends on

- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md): for each fixed $k$, the vectors $A_n e_k$ are distinct standard basis vectors, hence form an orthonormal sequence weakly converging to zero. For each fixed $n$, reflection $k\mapsto n-k$ is a bijection equal to its own inverse, so $A_n$ is unitary and $A_n^{-1}=A_n=A_n^*$. For finitely supported $x$, linearity gives $A_nx\rightharpoonup0$. For arbitrary $x$ approximate by a finitely supported $u$: each scalar error $|\langle y,A_n(x-u)\rangle|$ is bounded by $\|y\|\|x-u\|$, uniformly in $n$.
- [Strong operator convergence characterized by weak operator convergence](../../operator-theory/bounded-operators/tendsto-apply-iff-tendsto-inner-and-tend.md): weak operator convergence tests the matrix coefficients, whereas strong convergence tests the norm on each vector. Since $A_n^2=I$, direct multiplication gives $(A_n-zI)^{-1}=(A_n+zI)/(1-z^2)$. Its weak limit follows from the preceding calculation. Subtracting that limit leaves $A_n/(1-z^2)$, which has the asserted norm on every vector.
- [Adjoint of a bounded operator between Hilbert spaces](../../operator-theory/bounded-operators/hilbert-adjoint-operator.md): suppose $B(z)=(A-zI)^{-1}$ for a self-adjoint $A$. Its scalar factor is nonzero, so its range is $H$ and $A$ is everywhere defined. Inverting gives $A=(z+(1-z^2)/z)I=z^{-1}I$, whose adjoint is $\overline{z}^{-1}I$, different from $A$. This rules out even a single-parameter self-adjoint realization.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, 2nd ed.](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=193), AMS Graduate Studies in Mathematics 157 (2014), §6.6, Lemma 6.37 and proof, printed p. 181. The lemma assumes that the weak limit **is** a self-adjoint operator’s resolvent at the same parameter. The moving-reflection example and exact error above illustrate why that assumption matters; they are deductions, not Teschl’s stated example. See also §1.6, orthonormal-sequence example following (1.49), p. 55.
