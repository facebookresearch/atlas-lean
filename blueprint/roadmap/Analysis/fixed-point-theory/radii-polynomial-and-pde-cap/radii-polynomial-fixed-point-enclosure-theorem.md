# Radii polynomial theorem for Banach-space fixed-point enclosures

If the quadratic radii polynomial $p(r) = Y_0 + (Z_0 - 1)r + Z_2 r^2$ is strictly negative at some positive radius $r_0$, then the Newton-like map $T(x) = x - A F(x)$ is a strict contraction mapping $\overline{B}_{r_0}(\bar{x})$ into itself, certifying a unique zero of $F$ inside $\overline{B}_{r_0}(\bar{x})$.

**Theorem (Radii Polynomial Theorem).** Let $X$ and $Y$ be Banach spaces, let $F : U \to Y$ be $C^1$ on an open set $U \subseteq X$, let $\bar{x} \in U$, let $A \in \mathcal{B}(Y, X)$ be injective, and let $Y_0, Z_0, Z_2 \ge 0$ be valid radii-polynomial bounds for $T(x) = x - A F(x)$ on $\overline{B}_R(\bar{x}) \subseteq U$. Suppose there exists $r_0 \in (0, R]$ such that

$$
p(r_0) = Y_0 + (Z_0 - 1) r_0 + Z_2 r_0^2 < 0.
$$

Then:

1. **Strict contraction constant:** Because $Y_0 \ge 0$ and $r_0 > 0$, rearranging $p(r_0) < 0$ yields $\kappa := Z_0 + Z_2 r_0 < 1 - Y_0 / r_0 \le 1$, so $\|DT(z)\|_{\mathcal{B}(X)} \le \kappa < 1$ for all $z \in \overline{B}_{r_0}(\bar{x})$, and by the mean-value inequality $\|T(x) - T(y)\|_X \le \kappa \|x - y\|_X$ for all $x, y \in \overline{B}_{r_0}(\bar{x})$.
2. **Self-mapping:** For every $x \in \overline{B}_{r_0}(\bar{x})$,

$$
\|T(x) - \bar{x}\|_X \le \|T(x) - T(\bar{x})\|_X + \|T(\bar{x}) - \bar{x}\|_X \le (Z_0 + Z_2 r_0) r_0 + Y_0 = p(r_0) + r_0 < r_0,
$$

so $T(\overline{B}_{r_0}(\bar{x})) \subseteq \overline{B}_{r_0}(\bar{x})$.
3. **Unique enclosed zero:** By the Banach contraction mapping principle on the complete metric space $\overline{B}_{r_0}(\bar{x})$, $T$ possesses a unique fixed point $x^* \in \overline{B}_{r_0}(\bar{x})$. Since $A$ is injective, $x^*$ is the unique solution of $F(x) = 0$ in $\overline{B}_{r_0}(\bar{x})$, and $\|x^* - \bar{x}\|_X \le r_0$.

## Depends on

- [Newton-like operator and radii polynomial for a posteriori validation](newton-like-operator-and-radii-polynomial.md)

## Proof depends on

- [Newton-like operator and radii polynomial for a posteriori validation](newton-like-operator-and-radii-polynomial.md)

## Sources

- S. Day, J.-P. Lessard, and K. Mischaikow, *Validated continuation for equilibria of PDEs*, SIAM J. Numer. Anal. 45(4) (2007), 1398–1424, Theorem 3.1, [DOI:10.1137/050645968](https://doi.org/10.1137/050645968).
- J. B. van den Berg and J.-P. Lessard, *Rigorous numerics in dynamics*, Notices Amer. Math. Soc. 62(9) (2015), 1057–1061, Theorem 2, [DOI:10.1090/noti1276](https://doi.org/10.1090/noti1276).
