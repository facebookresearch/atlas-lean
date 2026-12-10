# Van Hove convergence of bounded domains

A sequence of bounded measurable domains $\Lambda_n \subset \mathbb{R}^d$ converges in the sense of Van Hove if its volume diverges while the relative volume of every fixed-width collar around its boundary vanishes.

Let $d \ge 1$ and let $\Lambda \subset \mathbb{R}^d$ be a bounded Lebesgue-measurable set. For any cube side length $a > 0$, tile $\mathbb{R}^d$ by the lattice of half-open cubes $C_a(k) = a k + [0, a)^d$ for $k \in \mathbb{Z}^d$. Define:

1. $N_a^-(\Lambda)$ as the number of cubes $C_a(k)$ completely contained in $\Lambda$;
2. $N_a^+(\Lambda)$ as the number of cubes $C_a(k)$ intersecting the closure $\overline{\Lambda}$.

For $r > 0$, also let $\partial_r \Lambda$ denote the $r$-neighborhood of $\partial \Lambda$, consisting of all $x \in \mathbb{R}^d$ with $\operatorname{dist}(x, \partial\Lambda) \le r$.

A sequence $(\Lambda_n)_{n \ge 1}$ of bounded measurable sets in $\mathbb{R}^d$ with $|\Lambda_n| > 0$ *converges to infinity in the sense of Van Hove* (written $\Lambda_n \to \infty$ in the Van Hove sense) if:

$$
\lim_{n \to \infty} |\Lambda_n| = +\infty
\qquad \text{and} \qquad
\lim_{n \to \infty} \frac{a^d \big(N_a^+(\Lambda_n) - N_a^-(\Lambda_n)\big)}{|\Lambda_n|} = 0
\quad \text{for every } a > 0.
$$

Equivalently, $|\Lambda_n| \to \infty$ and $|\partial_r \Lambda_n| / |\Lambda_n| \to 0$ for every $r > 0$. Expanding cubes $[-L_n, L_n]^d$, Euclidean balls $B(0, R_n)$, and sequences of convex domains with diverging inradius all satisfy Van Hove convergence; by contrast, thin slabs of fixed thickness $h > 0$ do not.

## Depends on

None.

## Proof depends on

None.

## Sources

- D. Ruelle, *Statistical Mechanics: Rigorous Results*, W. A. Benjamin, 1969, Chapter 2, Definition 2.1.1, [doi:10.1142/4090](https://doi.org/10.1142/4090).
- M. E. Fisher, "The free energy of a macroscopic system", *Archive for Rational Mechanics and Analysis* 17 (1964), 377–410, §2, [doi:10.1007/BF00250473](https://doi.org/10.1007/BF00250473).
