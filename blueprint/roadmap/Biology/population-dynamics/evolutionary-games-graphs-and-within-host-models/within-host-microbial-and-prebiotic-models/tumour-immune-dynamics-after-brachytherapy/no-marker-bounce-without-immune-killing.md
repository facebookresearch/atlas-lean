# No marker bounce without immune killing under decaying radiation

Let a tumour of size $x(t)$ follow the radiation-only model

$$\frac{dx}{dt} = \left(p_1 - s_1 e^{-\lambda t}\right) x, \qquad x(0) = x_0 > 0,$$

with $p_1 > 0$, $s_1 > 0$ and $\lambda > 0$, and let the serum marker concentration $z(t)$ (PSA) be produced by the tumour at rate $p\,x$, released by radiation-killed cells at rate $s e^{-\lambda t} x$, and cleared at rate $u > 0$:

$$\frac{dz}{dt} = \left(p + s e^{-\lambda t}\right) x - u z, \qquad z(0) = z_0,$$

with $p, s \ge 0$ and $p + s > 0$. Call a **bounce** a strict local minimum of $z$ at some time $b > 0$ followed by a strict local maximum at a later time $a > b$ (a transient rise that resolves on its own). Then $z$ has no bounce: there is a time $\tau^\ast \in [0,\infty]$ such that every strict local maximum of $z$ in $(0,\infty)$ lies in $(0, \tau^\ast]$ and every strict local minimum lies in $[\tau^\ast, \infty)$. The possible shapes of $z$ are therefore monotone, fall-then-rise, rise-then-fall, or rise-fall-rise, but never fall-rise-fall.

This precise statement and its proof below are derived on this page; the source does not print them and argues the no-bounce claim only intuitively (see the last paragraph).

## Expansion

Statement prerequisites:

- [Tumour burden under exponentially decaying radiation kill](tumour-burden-under-exponentially-decaying-radiation-kill.md)

Proof prerequisites:

- [Convexity of log-sum-exp with nonnegative nonzero weights](../../../../../StatisticalMechanics/random-cluster-model/convexity-of-the-free-energy-and-edge-densities/ivp2-kcgf-convex-on.md)

## Sources

- Y. Yamamoto et al., "Tumour and immune cell dynamics explain the PSA bounce after prostate cancer brachytherapy", British Journal of Cancer (2016), <https://doi.org/10.1038/bjc.2016.171> (PMC4947697), Materials and methods, "Mathematical modelling" (Equations 1a and 3), Results, "Model fitting and parameter comparisons", and Discussion (the intuitive no-bounce argument; the precise theorem on this page is derived here, not printed in the source).
