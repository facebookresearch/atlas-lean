# No bump above the peak of the kernel primitive

Let $w : \mathbb{R} \to \mathbb{R}$ satisfy the hypotheses of [Is Kernel](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/is-kernel.md) (continuous, even and integrable), and let $0 < x_0 < x_1$ be such that

1. $w(x) > 0$ for $0 \le x < x_0$ and $w(x_0) = 0$;
2. $w(x) < 0$ for $x > x_0$;
3. $w$ is nonincreasing on $[0, x_0]$;
4. $x_1$ is the unique point of $[0, \infty)$ at which $w$ attains its minimum over $[0, \infty)$, and $w$ is strictly increasing on $(x_1, \infty)$.

Let $\theta \in \mathbb{R}$ be a threshold and $H$ the [Heaviside](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/heaviside.md) firing function, $H(z) = 1$ for $z > 0$ and $H(z) = 0$ for $z \le 0$. A bump is a function $U : \mathbb{R} \to \mathbb{R}$ with $U(x) = \int_{\mathbb{R}} w(x - y)\, H(U(y) - \theta)\, dy$ for every $x$, that is, a stationary solution of $\partial_t u(x, t) = -u(x, t) + \int_{\mathbb{R}} w(x - y)\, H(u(y, t) - \theta)\, dy$ (the [Field Input](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/field-input.md) with threshold $\theta$ and no external input), for which there are $b_1 < b_2$ with $U(x) > \theta$ for $b_1 < x < b_2$, $U(x) < \theta$ for $x \notin [b_1, b_2]$, and $U(b_1) = U(b_2) = \theta$. Let $W(x) = \int_0^x w(y)\, dy$ be the [Kernel Primitive](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/kernel-primitive.md). If $\theta > W(x_0)$, there is no bump. Since $w > 0$ on $[0, x_0)$, $W(x_0) > 0$, so the hypothesis forces $\theta > 0$.

## Depends on

- [Is Kernel](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/is-kernel.md)
- [Kernel Primitive](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/kernel-primitive.md)
- [Heaviside](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/heaviside.md)
- [Field Input](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/field-input.md)

## Proof depends on

- [Necessary condition and bump profile](../../oscillators-populations-and-mean-field-models/amari-neural-field-bump-solutions/bump-condition-and-profile.md)
- [Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md)

## Sources

- Z. P. Kilpatrick, Ghosts of bump attractors in stochastic neural fields: bottlenecks and extinction, Discrete Contin. Dyn. Syst. Ser. B 21 (2016), 2211–2231: the model (1) with the Heaviside rate (3), p. 2212; conditions (i) to (iv) on $w$, p. 2212; no bump solutions when $\theta > W(x_0)$, Section 1, p. 2213; the threshold conditions defining a bump and the width condition $W(2a) = \theta$ for a bump of half-width $a$, Section 2.1, pp. 2213–2214. This page's own choices: the source works on a domain $(-x_\infty, x_\infty)$, and this page takes the whole line; the source's rate (3) takes $H(0) = 1$, and this page uses $H(0) = 0$; the source writes the bump conditions for an even bump centred at $0$, and this page allows any excited interval $(b_1, b_2)$; the source does not assume $w$ continuous; condition 3 reads the source's "decreasing" in (iii) as nonincreasing. <https://doi.org/10.3934/dcdsb.2016044>
- Original result: S. Amari, Dynamics of pattern formation in lateral-inhibition type neural fields, Biol. Cybern. 27 (1977), 77–87 (not read; unverified). <https://doi.org/10.1007/bf00337259>
