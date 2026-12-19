# Smale global Newton method for equilibrium

Under a boundary condition, the global Newton price flow started from almost every boundary point of a price domain leads to an equilibrium, giving a convergent price adjustment process.

**Setting.** Let $K\subseteq\mathbb{R}^n$, $n=\ell-1$, be a compact domain with smooth boundary $\partial K$ and let $f:K\to\mathbb{R}^n$ be $C^2$, for instance reduced excess demand on a compact set of positive relative prices. Assume that $0$ is a regular value of $f$ on $K$, and that at every $q\in\partial K$, $Df(q)$ is nonsingular, $f(q)\neq 0$, and $Df(q)^{-1}f(q)$ points strictly out of $K$. Require $\det Df$ to have the same sign on the entire boundary, so the chosen adjugate vector field points inward at every boundary point.

**Theorem (Smale 1976).** For almost every $q_0\in\partial K$, with $\sigma=\mathrm{sgn}\det Df(q_0)$, the solution of

$$
\dot q=-\sigma\,\mathrm{adj}\big(Df(q)\big)f(q),\qquad q(0)=q_0,
$$

enters $K$, remains in $K$, and satisfies $f(q(t))\to 0$; its trajectory is an arc ending at a zero of $f$.

## Depends on

- [Global Newton price flow](global-newton-price-flow.md)

## Proof depends on

None.

## Expansion

- By Sard's theorem, for almost every $q_0$ the direction $f(q_0)/\|f(q_0)\|$ is a regular value of $q\mapsto f(q)/\|f(q)\|$, so the component of $f^{-1}$ of the ray through $f(q_0)$ is a smooth arc.
- The boundary condition makes the initial velocity point inward and prevents the arc from leaving through $\partial K$ elsewhere without passing a zero.
- The ray property forces the arc to end at a zero of $f$, which the flow reaches in the limit.

## Sources

- [Smale, S. (1976). A convergent process of price adjustment and global Newton methods. Journal of Mathematical Economics 3, 107-120.](https://doi.org/10.1016/0304-4068(76)90019-7)
