# Mean-corrected truncations in the Hilbert norm

For $f\in D(X)$ and each integer $n\ge1$, put

$$f_n(x)=\mathbf 1_{[-n,n]}(x)\left(f(x)-\frac1{2n}\int_{-n}^n f(t)\,dt\right).$$

Then $f_n\in D_0$ and $\|f_n-f\|_2\to0$. Consequently $D_0$ is dense in all of $L^2(\mathbb R,dx)$. This convergence is in the original Hilbert norm; convergence in the graph norm of $X$ need not follow. For $f=\mathbf 1_{[-1/2,1/2]}$, for example, $\|X(f_n-f)\|_2^2=n/6$ for every $n\ge1$.

## Depends on

- [Zero-integral domain of the position multiplier](zero-integral-domain-of-the-position-multiplier.md)
- [Indicator function of a set](../../../../Algebra/algebraic-identities/indicator-one.md)
- [Bochner integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/integral.md)

## Proof depends on

- [Integrability on the position domain](integrability-on-the-position-domain.md)
- [Dominated convergence theorem along a countably generated filter](../../../../MeasureTheory/integration/convergence-theorems-and-modes-of-convergence/dominated-convergence-theorem/dominated-convergence-theorem-along-a-countably-generated-filter.md): first truncate an arbitrary square-integrable function to $[-n,n]$ for density of $D(X)$; for the corrected truncations, $|f_n|$ is bounded almost everywhere by $|f|+(\|f\|_1/2)\min(1,|x|^{-1})$, a common square-integrable majorant.
- [Integral of a constant on a set](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral-indicator-const.md): the characteristic function of $[-n,n]$ has integral $2n$, so subtracting this mean gives integral zero.

## Sources

- Gerald Teschl, [*Mathematical Methods in Quantum Mechanics*](https://www.mat.univie.ac.at/~gerald/ftp/book-schroe/schroe2.pdf#page=85), 2nd ed., AMS Graduate Studies in Mathematics 157, §2.2, p. 73, mean-corrected truncation and dominated-convergence proof between (2.42) and (2.43); density of the full multiplication domain after (2.15), p. 66.
