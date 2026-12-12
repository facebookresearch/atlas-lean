# Inference with optimal instruments estimated by Lasso or post-Lasso

*Setting.* For each $n$, observations $(y_i, x_i, d_i)$, $i = 1, \dots, n$, are independent, not necessarily identically distributed, and follow the [IV model with sparse optimal instruments](sparse-optimal-instruments-and-lasso.md) with a fixed number $k_d$ of regressors, $k_e$ of them endogenous, and $p = p_n$, $s = s_n$. Let $\hat D(x_i)$ stack, for the endogenous components, the Lasso or post-Lasso fits $f_i'\hat\beta_l$ computed with the penalty level and asymptotically valid loadings of [the first-stage rates](lasso-and-post-lasso-rates-under-heteroscedasticity.md), and, for the exogenous components, the components themselves. Let $\hat\alpha = (E_n[\hat D(x_i)d_i'])^{-1}E_n[\hat D(x_i)y_i]$. Put $\bar E[g_i] = n^{-1}\sum_i E[g_i]$, $Q = \bar E[D(x_i)D(x_i)']$, $\Omega = \bar E[\epsilon_i^2D(x_i)D(x_i)']$, and $D_i = D(x_i)$.

*Condition SM.*

1. The eigenvalues of $Q$ are bounded above and away from zero uniformly in $n$, and $E[\epsilon_i^2 \mid x_i]$ is bounded above and away from zero uniformly in $i$ and $n$; the instruments are normalized so that $\bar E[f_{ij}^2\epsilon_i^2] = 1$ for every $j \le p$ and $n$.
2. For some $q > 2$ and $q_\epsilon > 2$, uniformly in $n$,

    $$
    \max_{j \le p}\bar E[|f_{ij}\epsilon_i|^3] + \bar E[\|D_i\|_2^q|\epsilon_i|^{2q}] + \bar E[\|D_i\|_2^q] + \bar E[|\epsilon_i|^{q_\epsilon}] + \bar E[\|d_i\|_2^q] \lesssim 1.
    $$

3. $\log^3 p = o(n)$, and (a) $s\log(p \vee n)\, n^{2/q_\epsilon}/n \to 0$, (b) $s^2\log^2(p \vee n)/n \to 0$, (c) $\max_{j \le p}E_n[f_{ij}^2\epsilon_i^2] \lesssim_P 1$.

**Theorem.** Assume Conditions AS, RF (as stated on [the first-stage page](lasso-and-post-lasso-rates-under-heteroscedasticity.md)) and SM, the penalty level and asymptotically valid loadings of that page, and either Condition RE (for Lasso) or Condition SE together with $|\hat I_l \setminus \hat T_l| \lesssim 1 \vee |\hat T_l|$ almost surely (for post-Lasso). As $n \to \infty$:

1. $(Q^{-1}\Omega Q^{-1})^{-1/2}\sqrt n(\hat\alpha - \alpha_0)$ converges in distribution to $N(0, I)$, and the same holds with $\Omega$ and $Q$ replaced by $\hat\Omega = E_n[\hat\epsilon_i^2\hat D(x_i)\hat D(x_i)']$, $\hat\epsilon_i = y_i - d_i'\hat\alpha$, and $\hat Q = E_n[\hat D(x_i)\hat D(x_i)']$.
2. If $E[\epsilon_i^2 \mid x_i] = \sigma^2$ almost surely for all $i$, then $(\sigma^2Q^{-1})^{-1/2}\sqrt n(\hat\alpha - \alpha_0) \to N(0, I)$ in distribution, so $\hat\alpha$ attains the variance of [the optimal instrument](optimal-instrument-minimizes-the-iv-asymptotic-variance.md), and the same holds with $\sigma^2$ and $Q$ replaced by $\hat\sigma^2 = E_n[(y_i - d_i'\hat\alpha)^2]$ and $\hat Q$.

## Depends on

- [Sparse models for optimal instruments and Lasso estimation](sparse-optimal-instruments-and-lasso.md)
- [Rates for Lasso and post-Lasso with non-Gaussian, heteroscedastic errors](lasso-and-post-lasso-rates-under-heteroscedasticity.md)
- [The conditional mean of the regressors is the optimal instrument](optimal-instrument-minimizes-the-iv-asymptotic-variance.md)

## Proof depends on

- [Lindeberg–Feller central limit theorem](../../../../Probability/central-limit-theorems/lindeberg-feller-central-limit-theorem/lindeberg-feller-clt-triangular.md)

## Sources

- A. Belloni, D. Chen, V. Chernozhukov and C. Hansen, "Sparse models and methods for optimal instruments with an application to eminent domain", *Econometrica* 80(6):2369–2429, 2012, <https://doi.org/10.3982/ECTA9626>: Section 4.1, Condition SM and Theorem 3; Appendix, proof of Theorem 3.
