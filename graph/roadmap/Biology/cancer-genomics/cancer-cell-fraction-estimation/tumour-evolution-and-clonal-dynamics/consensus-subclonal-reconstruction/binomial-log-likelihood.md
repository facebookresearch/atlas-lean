# Binomial Log Likelihood

For purity $\rho$, variants $v_i = (n_i, r_i, C_i)$ and logits $\omega_i$, the sum over $i$ of
$\log\big(\binom{n_i}{r_i}\theta_i^{r_i}(1-\theta_i)^{n_i-r_i}\big)$, where $\theta_i$ is
`expectedVAF` at $\rho$, $v_i$ and $\omega_i$, and $\log$ is Lean's total real logarithm
($\log 0 = 0$ and $\log x = \log\lvert x\rvert$ for $x < 0$).
