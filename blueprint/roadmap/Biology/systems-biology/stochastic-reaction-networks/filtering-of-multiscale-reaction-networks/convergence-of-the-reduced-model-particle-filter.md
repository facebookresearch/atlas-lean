# Convergence of the reduced-model particle filter

This page is about a bootstrap particle filter for a stiff multiscale stochastic reaction network. The filter simulates only the cheap hybrid reduced model. The page asks how well this filter tracks the exact filter of the full network from noisy reporter observations when the particle number and the scaling parameter grow.

**Model.** An intracellular network with species $S_1, \dots, S_n$ and reactions $v_{\cdot j} \to v'_{\cdot j}$ ($j = 1, \dots, r$) with rate constants $k_j$ evolves under stochastic mass action,

$$X(t) = X(0) + \sum_{j=1}^r (v'_{\cdot j} - v_{\cdot j})\, R_j\Big(\int_0^t \lambda_j(X(s))\,ds\Big),$$

with independent unit-rate Poisson processes $R_j$. Here $X(t)$ is the vector of molecule counts of the species at time $t$. The vectors $v_{\cdot j} = (v_{1j}, \dots, v_{nj})^\top$ and $v'_{\cdot j} = (v'_{1j}, \dots, v'_{nj})^\top$ hold the non-negative integer stoichiometric coefficients of reaction $j$. The mass-action propensity is $\lambda_j(x) = k_j \prod_{i=1}^n \frac{x_i!}{(x_i - v_{ij})!}\mathbb 1_{\{x_i \ge v_{ij}\}}$, and $X(0)$ has a known distribution. For a scaling parameter $N$, species abundances scale as $N^{\alpha_i}$ and rate constants as $N^{\beta_j}$. Set $\alpha = (\alpha_1, \dots, \alpha_n)$, $X^N_i = N^{-\alpha_i}X_i$ and $\tilde\rho_j = \beta_j + v_{\cdot j}^\top\alpha$. Let $\Gamma_i^+ = \{j : v'_{ij} > v_{ij}\}$ and $\Gamma_i^- = \{j : v'_{ij} < v_{ij}\}$ be the reactions that increase and decrease species $i$. Let $\gamma_1 = \min_i\big(\alpha_i - \max_{j \in \Gamma_i^+\cup\Gamma_i^-}\tilde\rho_j\big)$ be the fastest time scale, and $X^{N,\gamma_1}(t) = X^N(tN^{\gamma_1})$. The **hybrid reduced model** $X^{\gamma_1}$ starts from $\lim_N X^N(0)$. It drops slow reactions ($\gamma_1 + \tilde\rho_j < 0$) and replaces fast reactions ($\gamma_1 + \tilde\rho_j > 0$) by their deterministic flux. It keeps reactions with $\gamma_1 + \tilde\rho_j = 0$ as Poisson jumps, so it is a piecewise-deterministic process. A process is non-explosive when its hitting time $\tau_c = \inf\{t : \|X(t)\| \ge c\}$ tends to $\infty$ almost surely as $c \to \infty$. Observations at times $t_1 < t_2 < \cdots$ are

$$Y_\ell(t_i) = h_\ell\big(X^{N,\gamma_1}(t_i)\big) + W_\ell(t_i), \qquad \ell = 1, \dots, m,$$

with bounded Lipschitz $h_\ell$ (e.g. saturating fluorescence of a reporter). The noise $W_\ell(t_i)$ is i.i.d. standard Gaussian and independent of the $R_j$. $\mathbb{P}$ is the probability measure on which the network and the observations are defined. The filter is $\pi^{N,\gamma_1}_{t_i}(\phi) = \mathbb{E}[\phi(X^{N,\gamma_1}(t_i)) \mid Y(t_1), \dots, Y(t_i)]$.

**Particle filter.** The Gaussian observation likelihood is $g(x, y) = \exp\big(\sum_{\ell=1}^m h_\ell(x)\,y_\ell - h_\ell(x)^2/2\big)$. The bootstrap particle filter with $M$ particles starts with $M$ particles drawn from the law of $X^N(0)$, each with weight $1/M$. At each observation time $t_i$, it does four steps:

1. It moves each particle $x_j$ forward from $t_{i-1}$ to $t_i$ with the transition kernel of the reduced model $X^{\gamma_1}$.
2. It sets the weight $w_j(t_i)$ proportional to $w_j(t_{i-1})\, g(x_j(t_i), Y(t_i))$.
3. It outputs $\bar\pi^{\gamma_1}_{M,t_i}(\phi) = \sum_{j=1}^M w_j(t_i)\,\phi(x_j(t_i))$.
4. It resamples to $M$ equally weighted particles.

**Theorem.** Assume $\lim_N X^N(0)$ exists and both the full and the reduced processes are non-explosive, and let $i \ge 1$ and $\phi$ be bounded continuous. Let $\bar\pi^{\gamma_1}_{M,t_i}(\phi)$ be the bootstrap particle filter with $M$ particles that simulates only the reduced model, weights by the Gaussian observation likelihood, and resamples by multinomial branching. Then for every $\delta > 0$,
$$\lim_{N\to\infty}\lim_{M\to\infty}\mathbb{P}\Big(\big|\bar\pi^{\gamma_1}_{M,t_i}(\phi) - \pi^{N,\gamma_1}_{t_i}(\phi)\big| > \delta\Big) = 0.$$

## Expansion

The particle-filter statement combines the convergence of the reduced-model filter to the exact filter as $N \to \infty$ with the classical almost-sure convergence of branching particle filters as $M \to \infty$.

## Sources

- Zhou Fang, Ankit Gupta and Mustafa Khammash, "Stochastic filters based on hybrid approximations of multiscale stochastic reaction networks", 2020 59th IEEE Conference on Decision and Control (CDC) (2020), 4616–4621, <https://doi.org/10.1109/cdc42340.2020.9304194>; numbering as in arXiv:2008.11682: Corollary 1.
