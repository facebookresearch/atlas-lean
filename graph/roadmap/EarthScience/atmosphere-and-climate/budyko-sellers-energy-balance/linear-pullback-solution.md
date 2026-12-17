# Pullback solution of the moving-equilibrium linear model

Let $n\ge 1$ be an integer, let $M$ be a real $n\times n$ matrix whose eigenvalues have negative real parts, and let $q:\mathbb R\to\mathbb R^n$ be continuously differentiable with bounded derivative. For $s\le t$ and $y\in\mathbb R^n$, write $x(t;s,y)$ for the value at time $t$ of the solution of $\dot x=M(x-q(t))$ with $x(s)=y$. For each $t\in\mathbb R$ and each fixed $y$, the pullback limit exists, is independent of $y$, and is given by

$$
x_*(t):=\lim_{s\to-\infty}x(t;s,y)=-\int_0^\infty e^{Mu}M q(t-u)\,du.
$$

The function $x_*:\mathbb R\to\mathbb R^n$ solves $\dot x=M(x-q(t))$ on all of $\mathbb R$.

## Depends on

None.

## Proof depends on

None.

## Sources

- P. Ashwin, S. Wieczorek, R. Vitolo, and P. Cox, "Tipping points in open systems: bifurcation, noise-induced and rate-dependent examples in the climate system", Philos. Trans. R. Soc. A 370(1962) (2012), 1166–1184, doi:10.1098/rsta.2011.0306; arXiv:1103.0169v5, Section 2, Eq. (5) and its derivation, p. 6.
