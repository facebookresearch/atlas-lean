# Exponential of a complex square matrix

For a complex $n\times n$ matrix $A$, the *exponential* of $A$ is the matrix

$$
\exp(A)=\sum_{j=0}^{\infty}\frac{1}{j!}A^j,
$$

where $A^0$ is the identity matrix and the series is summed entry by entry: for all $i,k\in\{1,\dots,n\}$, the $(i,k)$ entry of $\exp(A)$ is $\sum_{j\ge0}(A^j)_{ik}/j!$ when each of these $n^2$ series converges absolutely, and $\exp(A)$ is the zero matrix otherwise.

## Remarks

The source's claims beyond the statement above. For every $A$, the series converges in the matrix norm $\|A\|=\sup_{|x|=1}|Ax|$, where $|x|$ is the Euclidean norm of $x\in\mathbb C^n$ (Teschl, §3.1, (3.8) and (3.10), pp. 60–61, with Problems 3.2 and 3.4, p. 66): this is the case $X=\mathbb C^n$ of [For a bounded linear operator $A$ on a Banach space, the family $(e^{tA})_{t\in\mathbb{R}}$ is a one-parameter uniformly continuous group](../../operator-theory/bounded-operators/operator-norms-open-mapping-uniform-boundedness/bounded-extension-and-operator-convergence/exponential-of-a-bounded-operator-is-a-uniformly-continuous-group.md). The source also notes that convergence in this norm is entrywise convergence: matrices $B_m$ tend to a matrix $B$ in this norm exactly when $(B_m)_{ik}\to B_{ik}$ for every position $(i,k)$ (Teschl, §3.1, following (3.9), pp. 60–61; see also Problem 3.1, p. 65).

Mathlib defines `NormedSpace.exp` on every topological ring: as the sum of this series, with rational coefficients $1/j!$, when the ring admits a $\mathbb Q$-algebra structure, and as $1$ otherwise; this page states the case of complex $n\times n$ matrices, with the topology of entrywise convergence.

## Sources

- Gerald Teschl, [*Ordinary Differential Equations and Dynamical Systems*](https://www.mat.univie.ac.at/~gerald/ftp/book-ode/ode.pdf), AMS Graduate Studies in Mathematics 140, author-hosted version, §3.1, (3.7), p. 60; norm convergence following (3.10), p. 61.
