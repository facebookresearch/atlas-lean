# Equivalence of dynamic linear-Gaussian predictive coding and Kalman–Bucy filtering

Recursive variational free-energy minimization on a linear-Gaussian state-space generative model recovers the exact Kalman–Bucy filter, identifying sensory prediction errors with precision-weighted filter innovations.

**Theorem.** Consider the discrete-time linear-Gaussian dynamical generative model

$$
x_{t+1} = A x_t + w_t, \quad w_t \sim \mathcal{N}(0, Q), \qquad y_t = C x_t + v_t, \quad v_t \sim \mathcal{N}(0, R),
$$

with $Q \succ 0$, $R \succ 0$, Gaussian initial prior $x_0 \sim \mathcal{N}(\hat{x}_{0|-1}, P_{0|-1})$ ($P_{0|-1} \succ 0$), where $x_0$ and all the process and observation noises are mutually independent, across all times and across both families of noises. At each step $t \ge 0$, minimizing the conditional variational free energy over Gaussian filtering beliefs $q_t(x_t) = \mathcal{N}(\mu_t, P_t)$ given the predicted prior $\mathcal{N}(\hat{x}_{t|t-1}, P_{t|t-1})$ yields the exact Kalman update

$$
\hat{x}_{t|t} = \hat{x}_{t|t-1} + K_t\bigl(y_t - C\hat{x}_{t|t-1}\bigr), \qquad K_t = P_{t|t-1} C^\top\bigl(C P_{t|t-1} C^\top + R\bigr)^{-1},
$$

with updated posterior precision $P_{t|t}^{-1} = P_{t|t-1}^{-1} + C^\top R^{-1} C$, and, under an appropriate time-step scaling of the transition and of the noise covariances, still to be specified (item 3 of the expansion), the continuous-time limit recovers the Kalman–Bucy differential filter driven by precision-weighted sensory prediction errors.

## Depends on

- [Exactness of Gaussian variational free-energy minimization in linear-Gaussian models](linear-gaussian-exact-variational-posterior.md)
- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)

## Proof depends on


- [Exactness of Gaussian variational free-energy minimization in linear-Gaussian models](linear-gaussian-exact-variational-posterior.md)
- [Precision-weighted prediction-error message passing as free-energy gradient flow](precision-weighted-prediction-error-dynamics.md)
- [One-step conditional mean and covariance under linear dynamics](linear-kalman-prediction-step.md)

## Expansion

1. Given the observations before time $t$, factor the joint density of the current state and observation as $\mathcal N(y_t;Cx_t,R)\,\mathcal N(x_t;\hat{x}_{t|t-1},P_{t|t-1})$. Apply the linked exact linear-Gaussian variational minimization result to identify the minimizing filtering belief.
2. Verify by the Woodbury identity that $K_t=P_{t|t}C^\top R^{-1}$. Use the linked linear prediction result to propagate the posterior mean and covariance as $\hat{x}_{t+1|t}=A\hat{x}_{t|t}$ and $P_{t+1|t}=AP_{t|t}A^\top+Q$.
3. Specify the time-step scaling of the transition and of the process and observation noises. Justify the $\Delta t\to0^+$ limit that gives the Kalman–Bucy filtering SDE and matrix Riccati covariance ODE. Relate the resulting precision-weighted observation innovation to Friston’s generalized-coordinate prediction errors, specifying the assumptions under which the comparison is valid.

## Sources

- R. P. N. Rao and D. H. Ballard, "Dynamic model of visual recognition predicts neural response properties in the visual cortex," *Neural Computation* 9(4) (1997), 721–763. <https://doi.org/10.1162/neco.1997.9.4.721>
- K. Friston, "Hierarchical models in the brain," *PLoS Computational Biology* 4(11) (2008), e1000211. <https://doi.org/10.1371/journal.pcbi.1000211>
- R. E. Kalman, "A new approach to linear filtering and prediction problems," *Journal of Basic Engineering* 82(1) (1960), 35–45. <https://doi.org/10.1115/1.3662552>
- R. E. Kalman and R. S. Bucy, "New results in linear filtering and prediction theory," *Journal of Basic Engineering* 83(1) (1961), 95–108. <https://doi.org/10.1115/1.3658902>
