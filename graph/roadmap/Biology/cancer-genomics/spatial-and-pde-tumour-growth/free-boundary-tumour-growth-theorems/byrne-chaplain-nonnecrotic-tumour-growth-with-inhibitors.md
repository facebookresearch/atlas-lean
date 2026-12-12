# Byrne-Chaplain theorem on growth and stability of nonnecrotic avascular tumours with and without inhibitors

In the quasi-steady model of a nonnecrotic avascular tumour, the radius converges to a unique stable steady radius exactly when the apoptosis threshold $\tilde\sigma$ lies strictly between $0$ and the external nutrient level $\bar\sigma$.

Let $\bar\sigma, \tilde\sigma, s > 0$. In nondimensional form the nutrient in the tumour $\{\lvert x\rvert < R(t)\}$ solves $\Delta\sigma = \sigma$ with $\sigma = \bar\sigma$ on $\lvert x\rvert = R$, so $\sigma(r) = \bar\sigma R\sinh r/(r\sinh R)$, and mass balance gives $R^2 R' = s\int_0^R (\sigma - \tilde\sigma) r^2\,dr$. Set $g(R) = 3(R\coth R - 1)/R^2$ for $R > 0$, which decreases from $1$ to $0$.

**Theorem (Byrne–Chaplain 1995).** Under the hypotheses above the radius satisfies $R' = s\bar\sigma\,\tfrac{R}{3}\left( g(R) - \tilde\sigma/\bar\sigma \right)$, and if $0 < \tilde\sigma < \bar\sigma$ there is a unique steady radius $R_s > 0$, globally attracting for $R(0) > 0$,

$$
g(R_s) = \frac{\tilde\sigma}{\bar\sigma}, \qquad R(t) \to R_s \quad (t \to \infty) ,
$$

while if $\tilde\sigma \ge \bar\sigma$ the tumour regresses, $R(t) \to 0$. With a growth inhibitor produced by the tumour the steady radius decreases and, for nonlinear kinetics, several steady states can coexist.

## Depends on

None.

## Proof depends on

- [Strong maximum principle for uniformly elliptic operators](../../../../Analysis/partial-differential-equations/weak-solutions-of-elliptic-equations/elliptic-fredholm-regularity-and-maximum-principles/strong-maximum-principle-for-elliptic-operators.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Quasi-steady nutrient problem in a ball and its explicit solution
2. Radius ODE from mass conservation and the monotone function g
3. Existence, uniqueness and stability of the steady radius; effect of inhibitors

## Sources

- [H. M. Byrne and M. A. J. Chaplain, *Growth of nonnecrotic tumors in the presence and absence of inhibitors*, Math. Biosci. 130 (1995), 151-181](https://doi.org/10.1016/0025-5564(94)00117-3)
