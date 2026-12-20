# Uniqueness of the run threshold with perverse state monotonicity

In the [bank-run game with loan monitoring](bank-run-game-with-monitoring.md), take the balance sheet and rates as given and assume that $\delta D r_D > L$, that $\bar\xi < R_I r_D/R_D$, and that $\underline\xi < \xi_{ld}$ and $\xi_{ud} < \bar\xi$. These are the conclusions of the source's Lemmas 1 and 2, which it establishes only for suitable parameters: Lemma 1 rests on a perturbation argument that the authors verify in their numerical example, and Lemma 2 holds when marginal transaction benefits are small and savers' endowment is high. The assumptions are not vacuous: for instance $D = I = 1$, $L = 0.1$, $\delta = 0.5$, $r_D = 1$, $R_D = 1.2$, $R_I = 1.5$, $\omega = 0.9$, $X = 0.01$ and $\xi$ uniform on $[0.5, 1.2]$ give $\xi_{ld} \approx 0.675$, $\xi_{ud} \approx 0.907$ and $R_I r_D/R_D = 1.25$, with $\omega R_D > r_D$. Define the payoffs from waiting and from withdrawing of a patient depositor at the threshold by

$$
\Delta_{wt}(\xi) = \int_{\delta}^{\hat\lambda(\xi)} \omega D R_D\,\frac{d\lambda}{1 - \delta}, \qquad
\Delta_{wd}(\xi) = \int_{\delta}^{\theta(\xi)} D r_D\,\frac{d\lambda}{1 - \delta} + \int_{\theta(\xi)}^{1} \frac{\xi I + L}{\lambda}\,\frac{d\lambda}{1 - \delta}
$$

for $\xi$ in $[\xi_{ld}, \hat{\hat\xi})$, where $\hat{\hat\xi} = (D r_D - L)/I$ is the value at which $\theta(\xi) = 1$. The source obtains the run threshold as a solution $\xi^*$ of $\Delta_{wt}(\xi) = \Delta_{wd}(\xi)$, the indifference condition of a threshold depositor in the limit of vanishing signal noise; it asserts this limit without proof, and this page takes the equation as the definition of $\xi^*$. The equation has at most one solution in $[\xi_{ld}, \hat{\hat\xi})$: at any solution the elasticity of $\Delta_{wt}$ exceeds $1$ and that of $\Delta_{wd}$ is below $1$, so $\Delta_{wt} - \Delta_{wd}$ crosses zero only from below, although the payoff from waiting need not increase in $\xi$ throughout.

## Depends on

- [Bank-run game with loan monitoring](bank-run-game-with-monitoring.md)

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md)

The source proof (Proposition 1 with its Lemmas 5 and 6) compares elasticities at a solution. The elasticity of the payoff from waiting exceeds $1$ because $\delta D r_D - L > 0$ and $R_I r_D - \xi R_D > 0$. That of the payoff from withdrawing is below $1$ because one nonnegative summand of it grows linearly in $\xi$ and the others do not depend on $\xi$. Since both payoffs are equal and positive at a solution, the derivative of their difference is positive there. A continuously differentiable function whose derivative is positive at each of its zeros has at most one zero on an interval: between two consecutive zeros it would be positive just after the first and negative just before the second, so by the intermediate value theorem it would have another zero in between.

## Sources

- A. K. Kashyap, D. P. Tsomocos and A. P. Vardoulakis, "Optimal Bank Regulation in the Presence of Credit and Run Risk", *Journal of Political Economy* 132(3):772–823, 2024, [doi:10.1086/726909](https://doi.org/10.1086/726909), equation (29), Proposition 1 and Lemmas 5–6, under the conclusions of Lemmas 1 and 2; locators refer to the accepted manuscript deposited in the Oxford repository.
