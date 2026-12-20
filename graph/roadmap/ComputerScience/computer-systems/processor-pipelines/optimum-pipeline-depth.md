# Optimum pipeline depth

In the pipeline busy-time and stall-time model, fix the instruction count $N_I \ge 1$ and the hazard count $N_H \ge 1$, both integers. Let $t_p > 0$ be the total logic delay, $t_o > 0$ the latch overhead, $\alpha > 0$ the mean degree of superscalar processing and $\gamma > 0$ the weighted mean fraction of the pipeline stalled by a hazard. Hold these real parameters fixed as the depth $p$ varies.

For performance alone, the objective is to minimise the time per instruction

$$f(p) = \frac{t_o}{\alpha} + \frac{\gamma N_H t_p}{N_I} + \frac{t_p}{\alpha p} + \frac{\gamma N_H t_o}{N_I}\,p.$$

**Theorem (Hartstein–Puzak).** Over all real $p > 0$, the unique minimiser $p_{\mathrm{opt}}$ is the positive square root specified by

$$p_{\mathrm{opt}}^2 = \frac{N_I t_p}{\alpha\gamma N_H t_o}.$$

This is a continuous optimisation, not a choice among integer stage counts. It excludes both a run with no hazards and one in which hazards cause no stalls.

## Depends on

- [Pipeline busy-time and stall-time model](pipeline-busy-and-stall-time-model.md)
- [Real square root](../../../Analysis/special-functions/elementary-transcendental-functions/exponentials-logarithms-and-powers/real-square-root/sqrt.md)

## Proof depends on

- [Derivative of the reciprocal function](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-the-reciprocal-function.md)
- [Derivative of a product of functions with values in a normed algebra](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md)
- [Fréchet derivative of a sum](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/fr-chet-differentiability/sum.md)
- [A function with a derivative at a point is continuous there](../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/a-function-with-a-derivative-at-a-point-is-continuous-there.md)
- [Mean value theorem for real functions](../../../Analysis/real-functions/differential-calculus/mean-value-and-taylor-theorems/mean-value-theorem.md)

## Sources

- A. Hartstein and T. R. Puzak, [*Optimum Power/Performance Pipeline Depth*](https://www.cecs.uci.edu/~papers/micro03/pdf/hartstein-OptimumPower.pdf), MICRO-36, IEEE, 2003, §2, Eq. (1) and the adjoining parameter descriptions for the objective, the discussion before Eq. (2) and Eq. (2) for the continuous performance optimum, and §2.1 just before Eqs. (6a)–(6b) for the positive root.
- Earlier model credited in §2, reference [5] of the MICRO paper: A. Hartstein and T. R. Puzak, [*The optimum pipeline depth for a microprocessor*](https://doi.org/10.1109/ISCA.2002.1003557), ISCA, IEEE, 2002 (not read; unverified).
