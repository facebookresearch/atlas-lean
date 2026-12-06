# KPZ fixed point and 1:2:3 KPZ universality scaling

Under 1:2:3 KPZ scaling with height exponent $1/3$, space exponent $2/3$, and time exponent $1$, both TASEP and the 1D KPZ equation converge to the universal Markov process known as the KPZ fixed point, with Airy$_2$ / $F_2$ marginals.

Let $\mathrm{UC}$ denote the space of upper semicontinuous functions $\mathfrak{h}_0 : \mathbb{R} \to [-\infty, \infty)$ bounded above by $a + b|x|$ and not identically $-\infty$, equipped with the local hypograph topology. The **KPZ fixed point** $(\mathfrak{h}(t, x; \mathfrak{h}_0))_{t > 0, x \in \mathbb{R}}$ is the $\mathrm{UC}$-valued Markov process defined by the Matetski–Quastel–Remenik Fredholm-determinant transition probabilities built from Brownian scattering operators. It satisfies **1:2:3 scaling invariance** with rescaled initial data:

$$
\alpha\, \mathfrak{h}\bigl(\alpha^{-3} t,\; \alpha^{-2} x;\; \alpha^{-1} \mathfrak{h}_0(\alpha^2 \cdot)\bigr) \stackrel{d}{=} \mathfrak{h}(t, x; \mathfrak{h}_0), \qquad \alpha > 0.
$$

Under 1:2:3 rescaling, both the TASEP height function (Matetski–Quastel–Remenik) and the Cole–Hopf 1D KPZ solution $h$ in the $\frac{1}{2}$-coefficient normalization (Quastel–Sarkar Theorem 2.2(3), via $g(t, x) = h(2t, 2x)$ solving the $\frac{1}{4}$-coefficient equation) converge to the KPZ fixed point:

$$
\varepsilon^{1/2}\, h\bigl(2\varepsilon^{-3/2} t,\; 2\varepsilon^{-1} x\bigr) + \frac{\varepsilon^{-1} t}{12} \xrightarrow{d} \mathfrak{h}(t, x) \qquad (\varepsilon \downarrow 0).
$$

From narrow-wedge initial data, $\mathfrak{h}(1, x) + x^2$ is the stationary $\mathrm{Airy}_2$ process with one-point GUE Tracy–Widom $F_2$ marginals.

## Depends on

- [Johansson's theorem: Tracy–Widom $F_2$ current fluctuations in step-initial TASEP](../interacting-particle-systems/johansson-tasep-tracy-widom-current-fluctuations.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)

## Proof depends on

- [Johansson's theorem: Tracy–Widom $F_2$ current fluctuations in step-initial TASEP](../interacting-particle-systems/johansson-tasep-tracy-widom-current-fluctuations.md)
- [Cole–Hopf solution of the 1D Kardar–Parisi–Zhang (KPZ) equation](cole-hopf-solution-of-the-kpz-equation.md)

## Expansion

Decompose KPZ universality and the KPZ fixed point into four frontier stages:
1. **Biorthogonal TASEP transition formula:** derive the finite-time multi-point Fredholm determinant formula for TASEP from general initial data via Sasamoto–Borodin–Ferrari–Prähofer.
2. **1:2:3 scaling limit of TASEP (Matetski–Quastel–Remenik):** pass to the scaling limit of the TASEP Fredholm kernel to construct the KPZ fixed point transition semigroup on $\mathrm{UC}$.
3. **Directed landscape variational representation:** express $\mathfrak{h}(t, x)$ as the supremum of $\mathfrak{h}_0(y) + \mathcal{L}(0, y; t, x)$ via the Airy sheet and directed landscape.
4. **KPZ equation convergence to the KPZ fixed point:** establish 1:2:3 convergence of the Cole–Hopf KPZ equation to the KPZ fixed point (Quastel–Sarkar, 2023).

## Sources

- K. Matetski, J. Quastel, and D. Remenik, *The KPZ fixed point*, Acta Math. 227 (2021), 115–203, Theorem 3.13 and Theorem 4.1, [Project Euclid](https://doi.org/10.4310/ACTA.2021.v227.n1.a3).
- J. Quastel and S. Sarkar, *Convergence of exclusion processes and the KPZ equation to the KPZ fixed point*, J. Amer. Math. Soc. 36 (2023), 251–289, Theorem 1.1 and Theorem 2.2, [AMS](https://doi.org/10.1090/jams/999).
