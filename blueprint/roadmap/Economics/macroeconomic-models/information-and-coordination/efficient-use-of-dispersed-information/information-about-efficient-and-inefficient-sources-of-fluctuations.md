# Information about efficient and inefficient sources of fluctuations

Agents choose $k \in \mathbb{R}$ with payoff

$$U(k, K, \theta_1, \theta_2) = (\theta_1 + \theta_2)k - \tfrac12k^2 - \lambda\theta_2K,\qquad \lambda \in \bigl(\tfrac12, 1\bigr),$$

where $K$ is the mean action. The private return to $k$ is $\theta_1 + \theta_2$, and the social return is $\theta_1 + (1 - \lambda)\theta_2$. The fundamentals $\theta_1, \theta_2$ are independent
and normal. Agent $i$ observes private signals $x_{ni} = \theta_n + \xi_{ni}$, and everyone observes public signals $y_n = \theta_n + \varepsilon_n$, $n = 1, 2$. All noises are normal,
independent of one another and of $(\theta_1, \theta_2)$, and the private noises are independent across agents. Let $\sigma_n^2$ be the posterior variance of
$\theta_n$ given $(x_{ni}, y_n)$; it is the same for every agent. Welfare is ex ante utility $\mathbb{E}u$.

In the linear equilibrium, any increase in the precision of private or public information about $\theta_1$ raises welfare, and any increase in the precision of
private or public information about $\theta_2$ lowers welfare.

*Proof.* Here $U_{kK} = 0$, so the best response is $k_i = \mathbb{E}[\theta_1 + \theta_2 \mid I_i]$ whatever others do. That is linear in the signals, and by independence
it equals $E_1 + E_2$ with $E_n = \mathbb{E}[\theta_n \mid x_{ni}, y_n]$. By the projection property, $\mathbb{E}[\theta_nE_n] = \mathbb{E}[E_n^2]$, and by independence
$\mathbb{E}[\theta_nE_m] = \mu_n\mu_m$ for $n \ne m$, with $\mu_n = \mathbb{E}\theta_n$. The mean action is $K = K_1 + K_2$ with $K_n = \mathbb{E}[E_n \mid \theta, y]$, and

$$\mathbb{E}[\theta_2K] = \mathbb{E}[\theta_2E_2] + \mu_1\mu_2 = \mathbb{E}[E_2^2] + \mu_1\mu_2.$$

Hence

$$\mathbb{E}u = \tfrac12\mathbb{E}[E_1^2] + \bigl(\tfrac12 - \lambda\bigr)\mathbb{E}[E_2^2] + (1 - \lambda)\mu_1\mu_2 .$$

Since $\mathbb{E}[E_n^2] = \operatorname{Var}\theta_n + \mu_n^2 - \sigma_n^2$, welfare is $C - \tfrac12\sigma_1^2 + (\lambda - \tfrac12)\sigma_2^2$ with $C$ depending only on the prior. A higher precision of $x_{ni}$ or $y_n$ lowers $\sigma_n^2$, and $\lambda - \tfrac12 > 0$. $\square$

The source states this as its Corollary 9. The proof is this page's own.

## Depends on

None.

## Proof depends on

- [Orthogonality of the conditional-expectation residual](../../../../Probability/foundations/conditional-expectation-as-the-best-predictor/integral-sub-cond-exp-mul-eq-zero.md)
- [Normal–Normal conjugacy with known variance](../../../../ComputerScience/machine-learning/bayesian-inference-and-sampling/conjugate-priors/posterior-gaussian-likelihood-gaussian-r.md)
## Sources

- G.-M. Angeletos and A. Pavan, "Efficient use of information and social value of information", *Econometrica* 75(4):1103–1142, 2007, <https://doi.org/10.1111/j.1468-0262.2007.00783.x>, Section 6.4, Corollary 9 and footnote 18 (printed pp.1127–1128).
