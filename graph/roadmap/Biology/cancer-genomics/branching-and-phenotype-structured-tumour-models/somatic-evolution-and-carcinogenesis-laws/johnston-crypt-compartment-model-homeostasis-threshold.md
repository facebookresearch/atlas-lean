# Johnston-Edwards-Bodmer-Maini-Chapman theorem on homeostasis and tumourigenic threshold in colonic crypt compartment models

In compartment models of the colonic crypt, linear dynamics are homeostatic only on a codimension-one parameter set, while saturating feedback on differentiation gives a stable equilibrium that disappears when stem-cell renewal exceeds a threshold, modelling the onset of cancer.

Let $N_0, N_1, N_2 \ge 0$ be stem, transit-amplifying and differentiated cell numbers with $N_0' = (\alpha_1 - \beta_1(N_0) - \gamma_1)N_0$, $N_1' = \beta_1(N_0)N_0 + (\alpha_2 - \beta_2 - \gamma_2)N_1$, $N_2' = \beta_2N_1 - \gamma_3N_2$, with renewal, differentiation and death rates $\alpha_i, \beta_i, \gamma_i > 0$. In the linear model $\beta_1$ is constant; in the feedback model $\beta_1(N_0) = \beta_1 + \frac{kN_0}{1 + mN_0}$ with $k, m > 0$. Assume $\alpha_2 - \beta_2 - \gamma_2 < 0$.

**Theorem (Johnston–Edwards–Bodmer–Maini–Chapman 2007).** Under the hypotheses above the linear model has a nontrivial steady state if and only if $\alpha_1 - \beta_1 - \gamma_1 = 0$; otherwise populations decay or grow exponentially. In the feedback model, if $0 < \alpha_1 - \beta_1 - \gamma_1 < k/m$ there is a unique positive equilibrium, which is globally asymptotically stable for positive initial stem-cell numbers, with

$$
N_0^* = \frac{\alpha_1 - \beta_1 - \gamma_1}{k - m(\alpha_1 - \beta_1 - \gamma_1)} ,
$$

while if $\alpha_1 - \beta_1 - \gamma_1 \ge k/m$ no positive equilibrium exists and $N_0(t) \to \infty$: saturating feedback gives a threshold for unbounded growth.

## Depends on

None.

## Proof depends on

- [Routh–Hurwitz: a real 2 × 2 matrix is Hurwitz iff tr M < 0 < det M](../../../../Analysis/ordinary-differential-equations/linear-systems-and-fundamental-matrices/is-hurwitz-iff-trace-neg-and-det-pos.md)
- [Lyapunov's indirect method (linearized stability), conditional decay form](../../../../Analysis/ordinary-differential-equations/lyapunov-s-indirect-method/global-solution-decay-of-has-fderiv-at.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Compartment ODE models for stem, transit and differentiated cells
2. Linear analysis and the codimension-one homeostasis condition
3. Saturating feedback: equilibrium formula, global stability and the threshold for unbounded growth

## Sources

- [M. D. Johnston, C. M. Edwards, W. F. Bodmer, P. K. Maini and S. J. Chapman, *Mathematical modeling of cell population dynamics in the colonic crypt and in colorectal cancer*, Proc. Natl. Acad. Sci. USA 104 (2007), 4008-4013](https://doi.org/10.1073/pnas.0611179104)
