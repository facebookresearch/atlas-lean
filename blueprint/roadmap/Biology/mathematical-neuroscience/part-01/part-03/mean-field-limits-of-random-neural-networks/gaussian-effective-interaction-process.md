# Gaussian effective interaction process

This page defines the effective interaction process. In the mean-field limit of a multi-population network with random Gaussian synaptic weights, this Gaussian process replaces the summed synaptic input that one population sends to another. It is built from the mean and covariance of a given Gaussian process.

**Setting.** $N$ neurons are split into $P$ populations of sizes $N_1, \dots, N_P$. For each population $\beta$, $S_\beta$ is a bounded sigmoidal rate function. The weights from a neuron $j$ in population $\beta$ to a neuron $i$ in population $\alpha$ are independent Gaussians with population-dependent scaling,

$$J_{ij} \sim \mathcal N\!\Bigl( \frac{\bar J_{\alpha\beta}}{N_\beta},\ \frac{\sigma_{\alpha\beta}^2}{N_\beta} \Bigr), \qquad i \in \alpha,\ j \in \beta,$$

so $\bar J_{\alpha\beta}$ and $\sigma_{\alpha\beta}$ set the mean and the spread of the input from population $\beta$ to population $\alpha$. Let $X = (X_1, \dots, X_P)$ be a Gaussian process with values in $\mathbb R^P$ on a time interval $[t_0, T]$. Its mean is $\mu(t) = \mathbb E[X(t)]$. Its covariance matrix is $C(t,s) = \mathbb E[(X(t) - \mu(t))(X(s) - \mu(s))^{\mathsf T}]$, with diagonal entries $C_{\beta\beta}(t,s)$.

**Definition.** For the Gaussian process $X = (X_1, \dots, X_P)$ with mean $\mu(t)$ and covariance $C(t,s)$, define $m_\beta^X(t) = \mathbb E[S_\beta(X_\beta(t))]$ and $\Delta_\beta^X(t,s) = \mathbb E[S_\beta(X_\beta(t)) S_\beta(X_\beta(s))]$, and let $U^X = (U^X_{\alpha\beta})$ be the Gaussian process with

$$\mathbb E[U^X_{\alpha\beta}(t)] = \bar J_{\alpha\beta}\, m_\beta^X(t), \qquad \operatorname{Cov}\bigl(U^X_{\alpha\beta}(t), U^X_{\gamma\delta}(s)\bigr) = \begin{cases} \sigma_{\alpha\beta}^2\, \Delta_\beta^X(t,s) & \alpha = \gamma,\ \beta = \delta, \\ 0 & \text{otherwise,} \end{cases}$$

for $\alpha, \beta, \gamma, \delta \in \{1, \dots, P\}$. These moments are explicit Gaussian integrals: with $Dx = (2\pi)^{-1/2} e^{-x^2/2} dx$,

$$m_\beta^X(t) = \int_{\mathbb R} S_\beta\bigl(x \sqrt{C_{\beta\beta}(t,t)} + \mu_\beta(t)\bigr)\, Dx,$$

and $\Delta_\beta^X(t,s)$ is the corresponding two-dimensional Gaussian integral over the bivariate law of $(X_\beta(t), X_\beta(s))$.

## Expansion

In the network, let $V_j$ be the membrane potential of neuron $j$. The field that population $\beta$ sends to neuron $i$ of population $\alpha$ is $\eta_{i\beta} = \sum_{j \in \beta} J_{ij} S_\beta(V_j)$. Conditional on the potentials, this field is a sum of $N_\beta$ independent terms with mean $\bar J_{\alpha\beta} N_\beta^{-1} \sum_j S_\beta(V_j)$ and covariance $\sigma^2_{\alpha\beta} N_\beta^{-1} \sum_j S_\beta(V_j(t)) S_\beta(V_j(s))$. Propagation of chaos replaces the empirical averages by expectations under the limiting law, which yields a Gaussian field with the stated mean and covariance.

## Sources

- O. Faugeras, J. Touboul, B. Cessac, "A constructive mean-field analysis of multi-population neural networks with random synaptic weights and stochastic inputs", Frontiers in Computational Neuroscience (2009), Definition 2 (effective interaction process, Eq. 25) and Proposition 1 (Eqs. 26–27). <https://doi.org/10.3389/neuro.10.001.2009> (PMC2649202).
