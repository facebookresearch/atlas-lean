# Determinacy in the Markov-switching New Keynesian model

Let $\beta \in (0, 1)$, $\kappa > 0$, $\sigma > 0$, $\alpha_1, \alpha_2, \gamma_1, \gamma_2 \ge 0$, and let $P = (p_{ij})$ be a $2\times2$ stochastic matrix. In the source's New Keynesian model with a Markov-switching
policy rule $i_t = \alpha(s_t)\pi_t + \gamma(s_t)x_t$, write the model in state-contingent form: on a filtered probability space, $z_t = (\pi_{1t}, x_{1t}, \pi_{2t}, x_{2t})$ collects inflation and output in each policy regime, $E_t$ is the
expectation given information at $t$ excluding the current regime, and $u_t = (u^S_t, u^D_t)$ are bounded adapted shocks. The source's equations (82)–(83) read, for $i = 1, 2$,

$$\pi_{it} = \beta\sum_jp_{ij}E_t\pi_{j,t+1} + \kappa x_{it} + u^S_t,\qquad x_{it} = \sum_jp_{ij}E_tx_{j,t+1} - \sigma^{-1}\Bigl(\alpha_i\pi_{it} + \gamma_ix_{it} - \sum_jp_{ij}E_t\pi_{j,t+1}\Bigr) + u^D_t .$$

Call an adapted sequence $z_t$ with $\sup_t\|z_t\|_\infty < \infty$ satisfying these equations a *bounded solution*.

*Determinacy* (Section II and Appendix B). In the source's matrix form (86), $AY_t = BY_{t-1} + A\eta_t + Cu_t$, with $Y_t = (\pi_{1t}, \pi_{2t}, x_{1t}, x_{2t})$, the forecast errors $\eta_t$ of (84)–(85) and the matrices $A$, $B$, $C$ of (88)–(90), there is a unique bounded solution if and only if all the generalized eigenvalues of $(B, A)$ lie inside the unit circle; the minimum-state-variable solution is then the unique bounded solution.

The source states in its Appendix B that the determinacy argument of its Fisherian model applies directly to this model, and that a unique bounded
solution requires all four roots inside the unit circle. The solution concept is the source's
bounded state-contingent one, under which the minimum-state-variable solution is the bounded solution; the source notes that under the weaker
requirement of mean-square stability other stationary solutions can exist, as argued by Farmer, Waggoner and Zha. The determinacy regions and the
undetermined-coefficient solutions of Section II and Appendix B are not stated here.

## Depends on

None.

## Proof depends on

- [Tower property of conditional expectation](../../../../Probability/foundations/conditional-expectation/tower-property/tower-property.md)

## Sources

- T. Davig and E. M. Leeper, "Generalizing the Taylor principle", *American Economic Review* 97(3):607–635, 2007, <https://doi.org/10.1257/aer.97.3.607>, Appendix A, the closing paragraph on boundedness and stationarity, and Appendix B, equations (78)–(90) and the determinacy paragraph (pp.631–632).
