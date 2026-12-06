# Nonuniqueness of weak solutions of inviscid Burgers without an entropy condition

For the inviscid Burgers equation with upward step initial data, both a continuous rarefaction wave and a propagating shock are integral weak solutions, showing that weak formulation alone does not determine a unique solution.

Consider the Cauchy problem for the inviscid Burgers equation $u_t + (\tfrac{1}{2} u^2)_x = 0$ on $\mathbb{R} \times (0, \infty)$ with Riemann initial data $u_0(x) = 0$ for $x < 0$ and $u_0(x) = 1$ for $x > 0$. Define two distinct bounded functions on $\mathbb{R} \times (0, \infty)$:

$$
u_{\mathrm{sh}}(x, t) = \begin{cases} 0, & x < t / 2, \\ 1, & x > t / 2, \end{cases}
\qquad
u_{\mathrm{rf}}(x, t) = \begin{cases} 0, & x \le 0, \\ x / t, & 0 < x < t, \\ 1, & x \ge t. \end{cases}
$$

Then:

1. both $u_{\mathrm{sh}}$ and $u_{\mathrm{rf}}$ are integral weak solutions of the same Cauchy problem;
2. $u_{\mathrm{sh}}$ violates the Lax entropy condition along $x = t / 2$ because $f'(u_-) = 0 < 1/2 = s < 1 = f'(u_+)$;
3. $u_{\mathrm{rf}}$ is continuous for $t > 0$ and is the unique Kružkov entropy solution (by direct verification of the Kružkov entropy inequalities and Kružkov's $L^1$-contraction uniqueness theorem).

Direct verification checks that $u_{\mathrm{sh}}$ satisfies Rankine–Hugoniot with $s = (1/2 - 0)/(1 - 0) = 1/2$, while $u_{\mathrm{rf}}$ solves $u_t + u u_x = 0$ classically on each of the three open regions with zero jumps across $x = 0$ and $x = t$.

## Depends on

- [Integral weak solution of a scalar conservation law](weak-solution-of-scalar-conservation-law.md)
- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md)
- [Kružkov entropy solution of a multidimensional scalar conservation law](kruzkov-entropy-solution.md)

## Proof depends on

- [Rankine–Hugoniot jump condition across a smooth shock curve](rankine-hugoniot-jump-condition.md)
- [Lax entropy condition for scalar conservation laws](lax-entropy-condition-for-scalar-shocks.md)
- [Kružkov L¹ contraction, comparison principle and uniqueness theorem](kruzkov-l1-contraction-and-uniqueness.md)

## Sources

- [L. C. Evans, *Partial Differential Equations*, 2nd ed., AMS, 2010](https://doi.org/10.1090/gsm/019), Section 3.4.1, Example 2, pp. 141–142.
- [S. N. Kružkov, First order quasilinear equations in several independent variables, *Math. USSR-Sb.* 10 (1970), 217–243](https://doi.org/10.1070/SM1970v010n02ABEH002156), Section 3, Theorem 1, pp. 224–230.
