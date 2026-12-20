# A sufficient tracking bound from past equilibrium drift

Let $n\ge 1$ be an integer, let $M$ be a real $n\times n$ matrix whose eigenvalues have negative real parts, and let $q:\mathbb R\to\mathbb R^n$ be continuously differentiable with bounded derivative. For $s\le t$, write $x(t;s,0)$ for the value at time $t$ of the solution of $\dot x=M(x-q(t))$ initialized at the zero vector at time $s$. Let $x_*(t)=\lim_{s\to-\infty}x(t;s,0)$. Suppose $C,\beta>0$ satisfy $\|e^{Mu}\|_2\le C e^{-\beta u}$ for every $u\ge 0$, where the matrix norm is induced by the Euclidean vector norm. For $T\in\mathbb R$ and $R>0$, if

$$
\frac{C}{\beta}\sup_{s\le T}\|q'(s)\|_2<R,
$$

then $x_*$ tracks $q$ within radius $R$ on $(-\infty,T]$.

## Depends on

- [Fixed-radius tracking of a moving equilibrium](fixed-radius-equilibrium-tracking.md)

## Proof depends on

- [Pullback solution of the moving-equilibrium linear model](linear-pullback-solution.md)

## Sources

- P. Ashwin, S. Wieczorek, R. Vitolo, and P. Cox, "Tipping points in open systems: bifurcation, noise-induced and rate-dependent examples in the climate system", Philos. Trans. R. Soc. A 370(1962) (2012), 1166–1184, doi:10.1098/rsta.2011.0306; arXiv:1103.0169v5, Section 2, Eq. (6), and Section 2.2, Eqs. (12)–(13), pp. 6–8.
