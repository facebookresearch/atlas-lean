# The linear periodic equation with supply and loss

Let $\omega>0$ and let $\Lambda,\mu\colon\mathbb R\to\mathbb R$ be continuous and $\omega$-periodic, with $\Lambda\ge0$, $\overline\Lambda>0$ and $\overline\mu>0$, where $\overline f=\omega^{-1}\int_0^\omega f(s)\,ds$. Then $s'=\Lambda(t)-\mu(t)s$ has exactly one $\omega$-periodic solution,

$$
s_0(t)=\frac{\int_{t}^{t+\omega}\Lambda(\theta)\,e^{-\int_\theta^{t+\omega}\mu}\,d\theta}{1-e^{-\omega\overline\mu}},
$$

it is positive, and every solution satisfies $s(t)-s_0(t)\to0$ as $t\to\infty$, exponentially fast. Solutions with $s(0)\ge0$ stay nonnegative.

## Depends on

None.

## Proof depends on

- [Variation of constants for time-varying linear systems](../../../../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/variation-of-parameters-time-varying.md)

## Expansion

The statement and its proof are derived here; no further steps need pages.

## Sources

- César M. Silva, "Existence of periodic solutions for periodic eco-epidemic models with disease in the prey", Journal of Mathematical Analysis and Applications 453 (2017), 383–397, <https://doi.org/10.1016/j.jmaa.2017.03.074>, as background for the use of $s_0$.
- The statement and its proof are derived here.
