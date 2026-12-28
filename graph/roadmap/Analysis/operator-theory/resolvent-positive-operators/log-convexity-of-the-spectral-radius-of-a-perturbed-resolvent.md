# The spectral radius of $C(\lambda-B)^{-1}$ is nonincreasing and log-convex in $\lambda$

Let $B$ be a [resolvent-positive operator](resolvent-positive-operator.md) on an ordered Banach space $X$ whose closed cone is generating and normal, and let $C:D(B)\to X$ be a positive linear map, not assumed bounded. For real $\lambda>s(B)$ put

$$
K_\lambda=C(\lambda-B)^{-1}:X\to X.
$$

Then every $K_\lambda$ is a bounded positive operator, the map $\lambda\mapsto K_\lambda$ is continuous in operator norm on $(s(B),\infty)$, and its spectral radius satisfies:

1. $r(K_\mu)\le r(K_\lambda)$ whenever $s(B)<\lambda\le\mu$;
2. for $\lambda,\mu>s(B)$ and $0<\theta<1$,

    $$
    r(K_{\theta\lambda+(1-\theta)\mu})\le r(K_\lambda)^{\theta}\,r(K_\mu)^{1-\theta}.
    $$

Consequently $\lambda\mapsto r(K_\lambda)$ is continuous on $(s(B),\infty)$, and it is either identically zero or positive everywhere.

## Depends on

- [Resolvent-positive operators and their spectral bound](resolvent-positive-operator.md)
- [Spectral radius formula in a complex Banach algebra](../../operator-algebras/banach-algebras-and-functional-calculus/spectral-radius-formula.md)

## Proof depends on

- [The resolvent of a resolvent-positive operator is positive exactly to the right of the spectral bound](spectral-bound-of-a-resolvent-positive-operator.md)

## Expansion

Find the locators of the definitions in the papers of Arendt and Thieme. A formal proof needs three standard facts without a page here: a completely monotone function on a half-line is log-convex, a consequence of Bernstein's theorem; for a closed generating cone there is a constant $M$ such that every $x$ is $u-v$ with $u,v\ge0$ and $\|u\|+\|v\|\le M\|x\|$; and for a normal cone the same holds for bounded functionals.

## Sources

- W. Arendt, Resolvent positive operators, Proceedings of the London Mathematical Society (3) 54 (1987), 321–349 (not read; unverified), for the notion only.
- H. R. Thieme, Spectral bound and reproduction number for infinite-dimensional population structure and time heterogeneity, SIAM Journal on Applied Mathematics 70 (2009), 188–211, <https://doi.org/10.1137/080732870> (not read; unverified), for the notion only.
- The monotonicity, the log-convexity and the continuity are derived here.
