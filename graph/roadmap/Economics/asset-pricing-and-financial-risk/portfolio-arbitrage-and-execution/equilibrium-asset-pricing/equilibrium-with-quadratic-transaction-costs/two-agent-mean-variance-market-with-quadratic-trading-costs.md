# Two-agent mean–variance market with quadratic trading costs

On a filtered probability space carrying a one-dimensional Brownian motion $W$ on $[0, T]$ with its augmented filtration, a safe asset has price $1$ and a risky asset has price $dS_t = \mu_t\,dt + \sigma_t\,dW_t$ with terminal value $S_T = \mathcal S$, an exogenous $\mathcal F_T$-measurable random variable; $S_0$, $\mu$ and $\sigma$ are determined in equilibrium, with $\mu = \sigma\kappa$ for a market price of risk $\kappa \in H^2$. Here $H^2$ is the space of progressively measurable processes $\eta$ with $E\int_0^T \eta_t^2\,dt < \infty$, and $H^2_{\mathrm{BMO}}$ the space of those with $\sup_\tau E[\int_\tau^T \eta_t^2\,dt \mid \mathcal F_\tau]$ bounded over stopping times $\tau$.

- Two agents $n = 1, 2$ have risk aversions $\gamma_n > 0$, cumulative random endowments $dY^n_t = \beta^n_t\,dW_t$ with $\beta^n \in H^2$, and initial positions $x_n$ with $x_1 + x_2 = s$, the exogenous supply of the risky asset; $\bar\gamma = \gamma_1\gamma_2/(\gamma_1 + \gamma_2)$.
- *Frictionless problem:* over positions $\varphi$ with $\varphi_0 = x_n$ and $\sigma\varphi \in H^2$, maximize

    $$J^n(\varphi) = E\int_0^T(\mu_t\varphi_t - \frac{\gamma_n}{2}(\sigma_t\varphi_t + \beta^n_t)^2)\,dt.$$

- *Problem with quadratic costs:* over trading rates $\dot\varphi \in H^2$ with position $\varphi = x_n + \int_0^\cdot \dot\varphi_t\,dt$ and $\sigma\varphi \in H^2$, maximize

    $$J^n_\lambda(\dot\varphi) = E\int_0^T(\mu_t\varphi_t - \frac{\gamma_n}{2}(\sigma_t\varphi_t + \beta^n_t)^2 - \frac\lambda2\dot\varphi_t^2)\,dt$$

    for a cost parameter $\lambda > 0$.

- A price process with initial value $S_0$, expected returns $\mu$ and volatility $\sigma$ is a *(Radner) equilibrium*, without or with transaction costs, if $\mu = \sigma\kappa$ with $\kappa \in H^2$, $S_T = \mathcal S$, and the corresponding individual problems have solutions $\varphi^1, \varphi^2$ with $\varphi^1_t + \varphi^2_t = s$ for all $t$.

## Sources

- M. Herdegen, J. Muhle-Karbe and D. Possamaï, "Equilibrium asset pricing with transaction costs", *Finance and Stochastics* 25(2):231–275, 2021, <https://doi.org/10.1007/s00780-021-00449-4>, read from arXiv:1901.10989v4, whose arXiv comment states that it is forthcoming in the journal: Section 2, (2.1)–(2.4); Section 4, Definition 4.1 and the definition of $\bar\gamma$.
