# Admissible bump widths in lateral-inhibition neural fields

Consider the one-dimensional neural field $\partial_t u(x, t) = -u + \int_{\mathbb{R}} w(x - y)\, H(u(y, t) - h)\, dy + s$ with Heaviside firing rate $H$, threshold $h$ and constant input $s$, where the kernel $w$ is continuous, integrable and even, with $w(0) > 0$ and exactly one positive zero $x_0$, at which $w$ changes sign: $w > 0$ on $[0, x_0)$ and $w < 0$ on $(x_0, \infty)$ (lateral inhibition). A bump of width $a > 0$ is a stationary solution whose excited region $\{u > h\}$ is an interval of length $a$; after a translation it is $(0, a)$. Write $W(x) = \int_0^x w$, $W_m = \max_{x > 0} W(x)$ and $W_\infty = \int_0^\infty w$. A bump with excited region $(0, a)$ exists if and only if the profile $u_a(x) = s + W(x) - W(x - a)$ satisfies the three admissibility conditions

$$
W(a) = h - s, \qquad W(x) + W(a - x) > h - s \text{ for } 0 < x < a, \qquad W(x) - W(x - a) \le h - s \text{ for } x > a,
$$

and the bump is then $u_a$ (Oleynik, Ponosov and Wyller, Theorem 2.3; since $u_a$ is symmetric about $a/2$, the last condition also covers $x < 0$). Theorem 2.3 (ii) states the middle condition with the non-strict inequality $W(x) + W(a - x) \ge h - s$; the strict form is the one that matches the definition of a bump used here, since a point of $(0, a)$ where equality holds has $u_a = h$ and lies outside the excited region $\{u_a > h\}$, which is then not the interval $(0, a)$. When $0 < h - s$ and $W_\infty < h - s < W_m$, the first condition has exactly two roots $a_1 < x_0 < a_2$, with $w(a_1) > 0$ and $w(a_2) < 0$; so every bump has width $a_1$ or $a_2$, and there is a bump of width $a_i$ exactly when $a_i$ satisfies the other two conditions. If $h - s > W_m$, for instance if $h - s > \int_0^\infty |w|$, there is no bump.

## Depends on

- [Necessary condition and bump profile](../../amari-neural-field-bump-solutions/bump-condition-and-profile.md)
- [Amari's stability criterion for bump widths](../../amari-neural-field-bump-solutions/width-stability.md)
- [Is Kernel](../../amari-neural-field-bump-solutions/is-kernel.md)
- [Kernel Primitive](../../amari-neural-field-bump-solutions/kernel-primitive.md)
- [Heaviside](../../amari-neural-field-bump-solutions/heaviside.md)
- [Field Input](../../amari-neural-field-bump-solutions/field-input.md)

## Proof depends on

- [Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md)
- [No bump above the peak of the kernel primitive](no-bump-above-the-peak-of-the-kernel-primitive.md)

## Expansion

1. The model: the Amari equation with Heaviside firing, the hypotheses on $w$, and the definition of a bump.
2. The shape of $W$: it increases up to the positive zero $x_0$ of $w$, where it attains $W_m$ ([Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md)), and then decreases to $W_\infty$; hence for $\max(0, W_\infty) < h - s < W_m$ the equation $W(a) = h - s$ has exactly two positive roots $a_1 < x_0 < a_2$, with $w(a_1) > 0$ and $w(a_2) < 0$.
3. A root $a$ gives a bump exactly when it is admissible: the profile $u_a(x) = s + W(x) - W(x - a)$, which equals $h$ at $0$ and $a$, satisfies $u_a > h$ on $(0, a)$ and $u_a \le h$ outside $[0, a]$ (Oleynik, Ponosov and Wyller, Theorem 2.3).
4. Nonexistence for $h - s > W_m$: every bump of width $a$ satisfies $W(a) = h - s$ by the necessary condition, which is impossible when $h - s$ exceeds the maximum of $W$ (Gerstner, Kistler, Naud and Paninski, Section 18.3.1, equation (18.34)). [No bump above the peak of the kernel primitive](no-bump-above-the-peak-of-the-kernel-primitive.md) states the case $s = 0$ under Amari's further conditions that $w$ decreases on $[0, x_0]$ and has a unique minimum point on $[0, \infty)$, beyond which it strictly increases.
5. Amari's classification of bumps by the shape of $W$ and the value of $s$, the existence of bumps for smoothed Heaviside firing rates (Kishimoto and Amari 1979), and the existence of unstable bumps for such firing rates (Kostrykin and Oleynik), as separate statements.

## Sources

- A. Oleynik, A. Ponosov and J. Wyller, Iterative schemes for bump solutions in a neural field model, Differ. Equ. Dyn. Syst. 23 (2015), 79–98 (not read; unverified); Section 2, Theorem 2.3 of the preprint arXiv:1302.5322v1. <https://doi.org/10.1007/s12591-013-0191-5>, <https://arxiv.org/abs/1302.5322v1>
- V. Kostrykin and A. Oleynik, On the existence of unstable bumps in neural networks, Integral Equations Operator Theory 75 (2013), 445–458 (not read; unverified); Section 1 of the preprint arXiv:1112.2941v2. <https://doi.org/10.1007/s00020-013-2045-5>, <https://arxiv.org/abs/1112.2941v2>
- K. Kishimoto and S. Amari, Existence and stability of local excitations in homogeneous neural fields, J. Math. Biol. 7 (1979), 303–318 (not read; unverified). <https://doi.org/10.1007/BF00275151>
- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Section 18.3.1, equation (18.34). <https://doi.org/10.1017/CBO9781107447615>, <https://neuronaldynamics.epfl.ch/online/Ch18.S3.html>
- Z. P. Kilpatrick, Ghosts of bump attractors in stochastic neural fields: bottlenecks and extinction, Discrete Contin. Dyn. Syst. Ser. B 21 (2016), 2211–2231, Section 1, pp. 2212–2213, and Section 2.1, pp. 2213–2214. <https://doi.org/10.3934/dcdsb.2016044>
- Original result: S. Amari, Dynamics of pattern formation in lateral-inhibition type neural fields, Biol. Cybern. 27 (1977), 77–87 (not read; unverified). <https://doi.org/10.1007/bf00337259>
