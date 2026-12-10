# Well-posedness of the jump-diffusion SIRS model

This page concerns the SIRS epidemic model in which each compartment is driven by white noise and by Lévy jumps. It asks whether this stochastic system has a solution that exists for all time, is unique and stays nonnegative.

**Model.** Let $S_t, I_t, R_t$ be the susceptible, infectious and recovered populations, with recruitment $\Lambda$, transmission $\beta$, natural death $\nu$, recovery $\gamma$ and loss of immunity $\sigma$, all positive. Each compartment is perturbed by an independent standard Brownian motion $B^j$ ($j = 1, 2, 3$) of intensity $\lambda_j$. It is also perturbed by a compensated Poisson random measure $\tilde N(dt,dy) = N(dt,dy) - \pi(dy)\,dt$, where $N$ is a Poisson random measure and its Lévy measure $\pi$ is a finite measure on a measurable set $\mathbb{Y} \subset (0,\infty)$. The jump sizes are $\epsilon_j(y)$. Write $S_{t-}, I_{t-}, R_{t-}$ for the left limits of $S, I, R$ at time $t$. The system is

$$dS_t = (\Lambda - \beta S_{t-}I_{t-} - \nu S_{t-} + \sigma R_{t-})\,dt + \lambda_1 S_{t-}\,dB^1_t + \int_{\mathbb{Y}}\epsilon_1(y)S_{t-}\,\tilde N(dt,dy),$$

$$dI_t = (\beta S_{t-}I_{t-} - (\nu+\gamma)I_{t-})\,dt + \lambda_2 I_{t-}\,dB^2_t + \int_{\mathbb{Y}}\epsilon_2(y)I_{t-}\,\tilde N(dt,dy),$$

$$dR_t = (\gamma I_{t-} - (\nu+\sigma)R_{t-})\,dt + \lambda_3 R_{t-}\,dB^3_t + \int_{\mathbb{Y}}\epsilon_3(y)R_{t-}\,\tilde N(dt,dy).$$

The $\epsilon_j$ are bounded with $1 + \epsilon_j > 0$ and $\int_{\mathbb{Y}}\ln^2(1+\epsilon_j)\,d\pi < \infty$. Let $\mathbb{R}^3_+$ be the set of points of $\mathbb{R}^3$ whose three coordinates are all nonnegative.

**Theorem.** For every initial value in $\mathbb{R}^3_+$ there is a unique global nonnegative solution $(S_t, I_t, R_t)$ of the system above, defined for all times $t \ge 0$.

## Sources

- A. Tesfay, T. Saeed, A. Zeb, D. Tesfay, A. Khalaf and J. Brannan, "Dynamics of a Stochastic COVID-19 Epidemic Model with Jump-Diffusion", arXiv:2011.06280 (2020), Theorem 2 (Section 4.1), <https://doi.org/10.48550/arXiv.2011.06280>.
