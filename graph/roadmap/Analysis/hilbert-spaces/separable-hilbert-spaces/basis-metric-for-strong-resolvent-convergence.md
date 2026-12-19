# A countable basis metric for strong resolvent convergence

Fix an orthonormal basis $(e_j)_{j\ge1}$ of a separable complex Hilbert space $H$ (use only the available indices for a finite basis). For each self-adjoint operator $A$ on $H$ put $R_A=(A-iI)^{-1}$. Then

$$d(A,B)=\sum_j 2^{-j}\|(R_A-R_B)e_j\|$$

is a metric on the self-adjoint operators on $H$, allowing different operator domains. A sequence $A_n$ converges to $A$ in this metric if and only if $R_{A_n}v\to R_Av$ in norm for every $v\in H$, that is, in the strong resolvent sense at $i$.

## Depends on

- [Densely defined Hilbert operators and their adjoints](../../operator-theory/spectral-theory/densely-defined-hilbert-operators-and-adjoints.md)
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md)

## Proof depends on

- [Multiplication representation of a self-adjoint operator on a separable Hilbert space](../../operator-theory/spectral-theory/separable-unbounded-spectral-multiplication.md)
- [A separable Hilbert space admits a countable Hilbert basis](exists-countable-hilbert-basis.md)

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*, second edition](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=195), AMS Graduate Studies in Mathematics 157 (2014), §6.6: the definition of strong resolvent convergence, (6.49), p. 179, and the weighted basis formula used for $d$, (6.57) in Problem 6.20, printed p. 183. The operators here all act on the same Hilbert space. The main result is derived here.
