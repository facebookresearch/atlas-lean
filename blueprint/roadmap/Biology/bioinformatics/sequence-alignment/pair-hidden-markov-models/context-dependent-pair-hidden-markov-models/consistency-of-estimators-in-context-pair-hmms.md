# Consistency of estimators in context pair HMMs

This page concerns the estimation of evolutionary parameters from two homologous DNA sequences under a context-dependent pair hidden Markov model, through a continuous sub-parametrization. It asks whether the maximum-likelihood estimator and the Bayesian posterior settle on the true parameter as the observed sequences grow.

**Model.** An alignment of two homologous DNA sequences $X_{1:n}$ and $Y_{1:m}$ over a finite alphabet $\mathcal{A}$ is a hidden lattice path $Z_t = (N_t, M_t) = \sum_{s\le t}\varepsilon_s$. Its steps are $M = (1,1)$ (homologous site), $I_X = (1,0)$ and $I_Y = (0,1)$, and $(\varepsilon_t)$ is a stationary ergodic Markov chain with $3\times 3$ transition matrix $\pi$. Given the path, the letters form an order-one Markov chain whose dependence acts only between successive homologous positions:

$$\Pr(X_{N_s}, Y_{M_s}\mid\cdots) = \begin{cases}\tilde h(X_{N_s},Y_{M_s}\mid X_{N_{s-1}},Y_{M_{s-1}}) & \varepsilon_s = \varepsilon_{s-1} = M,\\ h(X_{N_s},Y_{M_s}) & \varepsilon_s = M \ne \varepsilon_{s-1},\\ f(X_{N_s}) & \varepsilon_s = I_X,\\ g(Y_{M_s}) & \varepsilon_s = I_Y.\end{cases}$$

Here $f$ and $g$ are probability measures on $\mathcal{A}$, $h$ is a probability measure on $\mathcal{A}^2$, and the context-dependent substitution kernel $\tilde h$ is a stochastic matrix on $\mathcal{A}^2$. The parameter is $\theta = (\pi, f, g, h, \tilde h)$, with the identifiability requirements $h \ne f\otimes g$, $\tilde h(\cdot\mid c,d) \ne f\otimes g$ for some $c,d$, and $\tilde h \ne h$. The set of all such parameters is $\Theta$, and the coordinates of $\theta$ are the entries of $\pi, f, g, h, \tilde h$. For $\delta > 0$, $\Theta_\delta$ is the set of parameters with all coordinates $\ge \delta$, and $\Theta_0$ is the set with all coordinates positive. The true parameter is $\theta_0 \in \Theta_0$, and "almost surely" refers to the law of the path and the sequences under $\theta_0$.

Let $Q_\theta(X_{1:n}, Y_{1:m}) = \Pr_\theta\big(\exists s : Z_s = (n,m);\ X_{1:n}, Y_{1:m}\big)$, summed over all paths from $(0,0)$ to $(n,m)$. The statistical-alignment criterion is $w_{n,m}(\theta) = \log Q_\theta(X_{1:n}, Y_{1:m})$. Let $w_t(\theta) = \log Q_\theta(X_{1:N_t}, Y_{1:M_t})$ along the true alignment length $t$. For $\theta\in\Theta_0$, $w(\theta) = \lim_t t^{-1}\mathbb{E}_{\theta_0}w_t(\theta)$, where $\mathbb{E}_{\theta_0}$ is expectation under $\theta_0$. This limit exists by [Likelihood limit in context-dependent pair HMMs](likelihood-limit-in-context-dependent-pair-hmms.md). For a prior probability measure $\nu$ on a parameter set $B_\delta$, the posterior distribution given $X_{1:n}$ and $Y_{1:m}$ is

$$\nu_{n,m}(d\beta) = \frac{Q_{\theta(\beta)}(X_{1:n}, Y_{1:m})\,\nu(d\beta)}{\int_{B_\delta} Q_{\theta(\beta')}(X_{1:n}, Y_{1:m})\,\nu(d\beta')}.$$

**Theorem.** Let $\beta\mapsto\theta(\beta)$ be a continuous parametrization $B\to\Theta$ (for example through evolutionary rates), let $B_\delta=\theta^{-1}(\Theta_\delta)$, and assume that $\beta_0\in B_\delta$, with $\theta(\beta_0)=\theta_0$, for some $\delta>0$. Let $\hat\beta_{n,m}=\operatorname{argmax}_{\beta\in B_\delta}w_{n,m}(\theta(\beta))$. If $\beta\mapsto w(\theta(\beta))$ has the unique maximizer $\beta_0$ on $B_\delta$, then $\hat\beta_{n,m}$ converges almost surely to $\beta_0$. If a prior $\nu$ on $B_\delta$ charges every neighbourhood of $\beta_0$, the posterior distributions converge almost surely to the point mass at $\beta_0$.

## Expansion

With equicontinuity, Wald's classical argument turns pointwise convergence of the criterion into consistency of its maximizer. Since $n\vee m \le t \le n+m$, the conclusions also hold as $n, m\to\infty$ without knowing the true alignment length.

## Depends on

- [Joint weight of sequences and an alignment's state path](../align-prob.md)
- [Likelihood limit in context-dependent pair HMMs](likelihood-limit-in-context-dependent-pair-hmms.md)

## Proof depends on

- [Likelihood limit in context-dependent pair HMMs](likelihood-limit-in-context-dependent-pair-hmms.md)

## Sources

- A. Arribas-Gil and C. Matias, "A context dependent pair hidden Markov model for statistical alignment", arXiv:1107.2798 (2011), Section 3, Corollary, <https://doi.org/10.48550/arXiv.1107.2798>.
