# Peak of the primitive of a lateral-inhibition kernel

Let $w : \mathbb{R} \to \mathbb{R}$ be continuous, even and integrable, and let $x_0 > 0$ be such that $w(x) > 0$ for $0 \le x < x_0$, $w(x_0) = 0$ and $w(x) < 0$ for $x > x_0$ (a lateral-inhibition kernel with positive zero $x_0$). Write $W(x) = \int_0^x w(y)\, dy$. Then $x_0$ is the only point of $(0, \infty)$ at which $W$ attains its maximum over $(0, \infty)$: $W(x) < W(x_0)$ for every $x > 0$ with $x \neq x_0$.

## Depends on

- [Is Kernel](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/is-kernel.md)
- [Kernel Primitive](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/kernel-primitive.md)

## Proof depends on

None.

## Sources

- Z. P. Kilpatrick, Ghosts of bump attractors in stochastic neural fields: bottlenecks and extinction, Discrete Contin. Dyn. Syst. Ser. B 21 (2016), 2211–2231, Section 1, pp. 2212–2213 (conditions (i) and (ii) on $w$, the primitive (4), and its single maximum on $(0, x_\infty)$ at $x_0$; the source works on a domain $(-x_\infty, x_\infty)$, and this page takes the whole line; the source does not assume $w$ continuous, and this page takes the Is Kernel hypotheses). <https://doi.org/10.3934/dcdsb.2016044>
- Original result: S. Amari, Dynamics of pattern formation in lateral-inhibition type neural fields, Biol. Cybern. 27 (1977), 77–87 (not read; unverified). <https://doi.org/10.1007/bf00337259>
