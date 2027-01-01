# Admissible bump widths in lateral-inhibition neural fields

Consider the one-dimensional neural field $\partial_t u(x, t) = -u + \int_{\mathbb{R}} w(x - y)\, H(u(y, t) - h)\, dy + s$ with Heaviside firing rate $H$, threshold $h$ and constant input $s$, where the kernel $w$ is continuous, integrable and even, with $w(0) > 0$ and exactly one positive zero $x_0$, at which $w$ changes sign: $w > 0$ on $[0, x_0)$ and $w < 0$ on $(x_0, \infty)$ (lateral inhibition). A bump of width $a > 0$ is a stationary solution whose excited region $\{u > h\}$ is an interval of length $a$; after a translation it is $(0, a)$. Write $W(x) = \int_0^x w$, $W_m = \max_{x > 0} W(x)$ and $W_\infty = \int_0^\infty w$. A bump with excited region $(0, a)$ exists if and only if the profile $u_a(x) = s + W(x) - W(x - a)$ satisfies the three admissibility conditions

$$
W(a) = h - s, \qquad W(x) + W(a - x) > h - s \text{ for } 0 < x < a, \qquad W(x) - W(x - a) \le h - s \text{ for } x > a,
$$

and the bump is then $u_a$ (Oleynik, Ponosov and Wyller, Theorem 2.3; since $u_a$ is symmetric about $a/2$, the last condition also covers $x < 0$). Theorem 2.3 (ii) states the middle condition with the non-strict inequality $W(x) + W(a - x) \ge h - s$; the strict form is the one that matches the definition of a bump used here, since a point of $(0, a)$ where equality holds has $u_a = h$ and lies outside the excited region $\{u_a > h\}$, which is then not the interval $(0, a)$. When $0 < h - s$ and $W_\infty < h - s < W_m$, the first condition has exactly two roots $a_1 < x_0 < a_2$, with $w(a_1) > 0$ and $w(a_2) < 0$; so every bump has width $a_1$ or $a_2$, and there is a bump of width $a_i$ exactly when $a_i$ satisfies the other two conditions. If $h - s > W_m$, for instance if $h - s > \int_0^\infty |w|$, there is no bump.

## Depends on

- [Heaviside](../../amari-neural-field-bump-solutions/heaviside.md), with $H(z)=1$ for $z>0$ and $H(z)=0$ for $z\le0$
- [Field Input](../../amari-neural-field-bump-solutions/field-input.md), for the right side of the equation
- [Kernel Primitive](../../amari-neural-field-bump-solutions/kernel-primitive.md), for $W$

## Proof depends on

- [Necessary condition and bump profile](../../amari-neural-field-bump-solutions/bump-condition-and-profile.md), for the direction from a bump to the three conditions
- [Two widths at a level between the tail and the peak of the kernel primitive](two-widths-between-the-tail-and-the-peak-of-the-kernel-primitive.md), for the two roots and for the case $h - s > W_m$
- [Peak of the primitive of a lateral-inhibition kernel](peak-of-the-primitive-of-a-lateral-inhibition-kernel.md), for $W_m = W(x_0)$

## Related results

- [Amari's stability criterion for bump widths](../../amari-neural-field-bump-solutions/width-stability.md), for the stability of the bumps, which this statement does not use
- [No bump above the peak of the kernel primitive](no-bump-above-the-peak-of-the-kernel-primitive.md), the case $s = 0$ under further conditions on $w$

## Expansion

The steps 1 to 4 that were named here are covered: the model is the one of the linked definitions, the shape of $W$ and the two roots are on the page of the two widths, and the admissibility and the nonexistence follow from the bump equation, since a bump with excited region $(0, a)$ has the profile $u_a$. What remains is the comparison with Theorem 2.3 of Oleynik, Ponosov and Wyller, and the separate statements of step 5: Amari's classification of bumps by the shape of $W$ and the value of $s$, the existence of bumps for smoothed Heaviside firing rates (Kishimoto and Amari 1979), and the existence of unstable bumps for such firing rates (Kostrykin and Oleynik).

## Sources

- A. Oleynik, A. Ponosov and J. Wyller, Iterative schemes for bump solutions in a neural field model, Differ. Equ. Dyn. Syst. 23 (2015), 79–98, Section 2, Theorem 2.3 (numbering of arXiv:1302.5322). <https://doi.org/10.1007/s12591-013-0191-5>
- V. Kostrykin and A. Oleynik, On the existence of unstable bumps in neural networks, Integral Equations Operator Theory 75 (2013), 445–458, Section 1. <https://doi.org/10.1007/s00020-013-2045-5>
- K. Kishimoto and S. Amari, Existence and stability of local excitations in homogeneous neural fields, J. Math. Biol. 7 (1979), 303–318. <https://doi.org/10.1007/BF00275151>
- W. Gerstner, W. M. Kistler, R. Naud and L. Paninski, *Neuronal Dynamics*, Cambridge University Press, 2014, Section 18.3.1. <https://doi.org/10.1017/CBO9781107447615>
- Original result: S. Amari, Dynamics of pattern formation in lateral-inhibition type neural fields, Biol. Cybern. 27 (1977), 77–87. <https://doi.org/10.1007/bf00337259>
