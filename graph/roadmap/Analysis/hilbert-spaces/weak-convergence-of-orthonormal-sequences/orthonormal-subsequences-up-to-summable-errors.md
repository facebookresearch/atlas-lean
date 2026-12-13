# Weak convergence of unit vectors characterized by orthonormal subsequence approximation

Let $(u_n)$ be a sequence of unit vectors in a real or complex Hilbert space. It tends weakly to zero if and only if every subsequence has a further subsequence $(v_j)_{j\ge1}$ and an orthonormal sequence $(e_j)_{j\ge1}$ with $\sum_j\|v_j-e_j\|<\infty$.

In the weakly null case the selection can meet **both** of the following budgets. Given any positive summable tolerances $(\eta_j)$ and any $\delta>0$, one can choose $v_j$ within the prescribed subsequence so that $\|v_j-e_j\|\le\eta_j$ for every $j$ and

$$
 \sum_{i\ne j}|\langle v_i,v_j\rangle|\le\delta.
$$

Consequently every finitely supported scalar family $(a_j)$ satisfies

$$
 \left|\left\|\sum_j a_jv_j\right\|^2-\sum_j|a_j|^2\right|\le\delta\,\|a\|_\infty^2.
$$

In particular $\sqrt N$ times the norm of the mean of any $N$ distinct selected vectors tends to one as $N\to\infty$, uniformly in the chosen indices, even when the vectors are independently multiplied by scalars of modulus one.

## Depends on

- [Fourier coefficients along an orthonormal sequence tend to $0$](tendsto-inner-at-top-zero.md): weak convergence to zero means $\langle h,u_n\rangle\to0$ for each fixed test vector $h$. For orthonormal sequences this decay follows from square summability of the coefficients; for a general unit sequence its terms need not be orthogonal.

## Proof depends on

- [Closed subspaces as ranges of orthogonal projections](../hilbert-projection-theorem/closed-subspaces-and-ranges-of-orthogonal-projections.md): start with any subsequence of a weakly null unit sequence. Having chosen $v_1,\ldots,v_{j-1}$ and their orthonormalized vectors, project onto their common finite-dimensional span by $P$ (zero for $j=1$). The projection norm of each successive candidate tends to zero, because its square is a finite sum of squares of coefficients against the fixed orthonormal vectors. Pick $v_j$ beyond the last index with $q=\|Pv_j\|\le\min(1/2,\eta_j/2,\delta 2^{-j}/(2j))$. Put $r=v_j-Pv_j$ and $e_j=r/\|r\|$. Here $\|r\|=\sqrt{1-q^2}>0$; the new $e_j$ is orthogonal to the old span and enlarges it by precisely the same direction as $v_j$. Also $\|v_j-e_j\|\le q+1-\sqrt{1-q^2}\le2q\le\eta_j$. For $i<j$, $v_i$ is a unit vector in the old span, so $|\langle v_i,v_j\rangle|\le q$. The two orders of these pairs contribute at most $2(j-1)q\le\delta 2^{-j}$. Summing in $j$ gives the claimed absolute off-diagonal bound. Expanding the squared norm of a finite linear combination cancels the diagonal terms and gives the coefficient inequality by the triangle inequality. For $N$ coefficients of modulus one and all others zero, the squared norm of the sum differs from $N$ by at most $\delta$, independent of the indices or phases. Division by $N$ and taking square roots gives the uniform limit.
- [An orthonormal sequence tends weakly to $0$](tendsto-apply-at-top-zero.md): for the converse, summable norm errors tend to zero, so every continuous linear functional tends to zero on the selected vectors, just as it does on the approximating orthonormal sequence. If the original sequence were not weakly null, some functional would have absolute value bounded below by a positive number along an entire subsequence. No further subsequence of it could satisfy that decay.

## Related topics

- [Banach–Saks theorem for uniformly convex spaces](../../banach-spaces/geometry-of-banach-spaces/banach-saks.md): gives norm convergence of selected Cesàro means in uniformly convex spaces, without orthonormal approximants or the uniform Hilbert-space norm asymptotic above.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=67), 2nd ed., AMS Graduate Studies in Mathematics 157 (2014), §1.6, definition (1.49) and the following orthonormal-sequence example, printed p. 55, for weak convergence tested by inner products and weak decay of an orthonormal sequence. The reverse subsequence characterization, simultaneous approximation and Gram budgets, and the uniform mean asymptotic are deductions here.
