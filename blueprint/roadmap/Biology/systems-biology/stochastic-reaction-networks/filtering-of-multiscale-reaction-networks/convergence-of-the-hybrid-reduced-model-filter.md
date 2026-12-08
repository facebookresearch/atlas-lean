# Convergence of the hybrid reduced-model filter

This page is about tracking the latent state of a stiff multiscale stochastic reaction network from noisy reporter observations. It asks how the exact filter compares, for a large scaling parameter $N$, with a second filter. That filter uses the dynamics of the cheaper hybrid reduced model but is fed the true observations.

**Model.** An intracellular network with species $S_1, \dots, S_n$ and reactions $v_{\cdot j} \to v'_{\cdot j}$ ($j = 1, \dots, r$) with rate constants $k_j$ evolves under stochastic mass action,

$$X(t) = X(0) + \sum_{j=1}^r (v'_{\cdot j} - v_{\cdot j})\, R_j\Big(\int_0^t \lambda_j(X(s))\,ds\Big),$$

with independent unit-rate Poisson processes $R_j$. Here $X(t)$ is the vector of molecule counts of the species at time $t$. The vectors $v_{\cdot j} = (v_{1j}, \dots, v_{nj})^\top$ and $v'_{\cdot j} = (v'_{1j}, \dots, v'_{nj})^\top$ hold the non-negative integer stoichiometric coefficients of reaction $j$. The mass-action propensity is $\lambda_j(x) = k_j \prod_{i=1}^n \frac{x_i!}{(x_i - v_{ij})!}\mathbb 1_{\{x_i \ge v_{ij}\}}$, and $X(0)$ has a known distribution. For a scaling parameter $N$, species abundances scale as $N^{\alpha_i}$ and rate constants as $N^{\beta_j}$. Set $\alpha = (\alpha_1, \dots, \alpha_n)$, $X^N_i = N^{-\alpha_i}X_i$ and $\tilde\rho_j = \beta_j + v_{\cdot j}^\top\alpha$. Let $\Gamma_i^+ = \{j : v'_{ij} > v_{ij}\}$ and $\Gamma_i^- = \{j : v'_{ij} < v_{ij}\}$ be the reactions that increase and decrease species $i$. Let $\gamma_1 = \min_i\big(\alpha_i - \max_{j \in \Gamma_i^+\cup\Gamma_i^-}\tilde\rho_j\big)$ be the fastest time scale, and $X^{N,\gamma_1}(t) = X^N(tN^{\gamma_1})$. The **hybrid reduced model** $X^{\gamma_1}$ starts from $\lim_N X^N(0)$. It drops slow reactions ($\gamma_1 + \tilde\rho_j < 0$) and replaces fast reactions ($\gamma_1 + \tilde\rho_j > 0$) by their deterministic flux. It keeps reactions with $\gamma_1 + \tilde\rho_j = 0$ as Poisson jumps, so it is a piecewise-deterministic process. A process is non-explosive when its hitting time $\tau_c = \inf\{t : \|X(t)\| \ge c\}$ tends to $\infty$ almost surely as $c \to \infty$. Observations at times $t_1 < t_2 < \cdots$ are

$$Y_\ell(t_i) = h_\ell\big(X^{N,\gamma_1}(t_i)\big) + W_\ell(t_i), \qquad \ell = 1, \dots, m,$$

with bounded Lipschitz $h_\ell$ (e.g. saturating fluorescence of a reporter). The noise $W_\ell(t_i)$ is i.i.d. standard Gaussian and independent of the $R_j$. Write $Y(t_1{:}t_i) = (Y(t_1), \dots, Y(t_i))$ for the observations up to time $t_i$. The filter is $\pi^{N,\gamma_1}_{t_i}(\phi) = \mathbb{E}[\phi(X^{N,\gamma_1}(t_i)) \mid Y(t_1), \dots, Y(t_i)]$.

**Theorem.** Assume $\lim_N X^N(0)$ exists and both the full and the reduced processes are non-explosive. Let $\tilde\pi^{N,\gamma_1}_{t_i}(\phi)$ be the filter computed with the reduced model's dynamics but fed the true observations $Y(t_1{:}t_i)$. Then for every $i \ge 1$ and every bounded continuous $\phi$,
$$\pi^{N,\gamma_1}_{t_i}(\phi) - \tilde\pi^{N,\gamma_1}_{t_i}(\phi) \longrightarrow 0 \quad \text{in probability as } N \to \infty.$$

## Expansion

By the Kang–Kurtz separation-of-time-scales theorem, $X^{N,\gamma_1} \Rightarrow X^{\gamma_1}$ in the Skorokhod topology on finite intervals, hence at finitely many observation times. The filter is a ratio of expectations under a reference measure in which observations are independent standard Gaussians, via the Kallianpur–Striebel formula with likelihood weights $\prod_j g(X(t_j), Y(t_j))$. Because $h$ is bounded and continuous, these weights are bounded continuous functionals of the path at the observation times. So weak convergence of the state transfers to the numerator and denominator, and the denominator stays bounded away from $0$.

## Sources

- Zhou Fang, Ankit Gupta and Mustafa Khammash, "Stochastic filters based on hybrid approximations of multiscale stochastic reaction networks", 2020 59th IEEE Conference on Decision and Control (CDC) (2020), 4616–4621, <https://doi.org/10.1109/cdc42340.2020.9304194>; numbering as in arXiv:2008.11682: Theorem 1.
