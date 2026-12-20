# A countable basis metric for strong resolvent convergence

Fix an orthonormal basis $(e_j)_{j\ge1}$ of a separable complex Hilbert space $H$ (use only the available indices for a finite basis). For each self-adjoint operator $A$ on $H$ put $R_A=(A-iI)^{-1}$. Then

$$d(A,B)=\sum_j 2^{-j}\|(R_A-R_B)e_j\|$$

is a metric on the self-adjoint operators on $H$, allowing different operator domains. A sequence $A_n$ converges to $A$ in this metric if and only if $R_{A_n}v\to R_Av$ in norm for every $v\in H$, that is, in the strong resolvent sense at $i$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md)
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md)

## Expansion

A good expansion links:

- A definition page for strong resolvent convergence of self-adjoint operators (Teschl, §6.6, (6.49), p. 179).
- A page stating that the adjoint of a densely defined operator on a Hilbert space is closed.
- A page for the resolvent at $i$ of a self-adjoint operator $A$: $A-iI$ is a bijection from $D(A)$ onto $H$, and its inverse is bounded with norm at most $1$ and has range $D(A)$.
- A page stating that bounded operators with a common norm bound that converge strongly on a set with dense linear span converge strongly on the whole space.
- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md), for the adjoint and self-adjointness.
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md), for the basis $(e_j)$.
- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/spectral-measures-and-integrals/separable-unbounded-spectral-multiplication.md), as an alternative route to the resolvent bound.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=195), AMS Graduate Studies in Mathematics 157 (2014), §6.6: the definition of strong resolvent convergence, (6.49), p. 179, and the weighted basis formula used for $d$, (6.57) in Problem 6.20, printed p. 183. The operators here all act on the same Hilbert space. The main result is derived here.
