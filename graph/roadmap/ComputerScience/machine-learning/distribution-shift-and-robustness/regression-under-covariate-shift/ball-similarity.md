# Integrated inverse ball mass

Let $P$ and $Q$ be Borel probability measures on the unit interval with its usual distance.
For $x\in[0,1]$ and $h>0$, let $B(x,h)=\{z\in[0,1]:|z-x|\le h\}$. The similarity measure of
Pathak, Ma and Wainwright at scale $h$ is

$$
\rho_h(P,Q)=\int_{[0,1]} \frac{1}{P(B(x,h))}\,dQ(x).
$$

This is a nonnegative extended integral: zero ball mass gives an infinite integrand. The order
matters in the definition: $P$ supplies the ball mass and $Q$ supplies the centers.

## Depends on

- [Lower Lebesgue integral](../../../../MeasureTheory/integration/nonnegative-lebesgue-integral/lebesgue-integral/lintegral.md)

## Proof depends on

None.

## Sources

- R. Pathak, C. Ma and M. J. Wainwright, [*A new similarity measure for covariate shift with applications to nonparametric regression*](https://proceedings.mlr.press/v162/pathak22a/pathak22a.pdf), ICML 2022, PMLR 162, §§1.1–1.2, (1), in the unit interval setting of §§2.3–2.4.
