# Likelihood limit in context-dependent pair HMMs

This page concerns the statistical alignment of two homologous DNA sequences under a pair hidden Markov model whose substitution law depends on the previous homologous pair. It asks how the alignment log-likelihood, divided by the alignment length, behaves as the alignment grows, and where its limit is largest.

**Model.** An alignment of two homologous DNA sequences $X_{1:n}$ and $Y_{1:m}$ over a finite alphabet $\mathcal{A}$ is a hidden lattice path $Z_t = (N_t, M_t) = \sum_{s\le t}\varepsilon_s$. Its steps are $M = (1,1)$ (homologous site), $I_X = (1,0)$ and $I_Y = (0,1)$, and $(\varepsilon_t)$ is a stationary ergodic Markov chain with $3\times 3$ transition matrix $\pi$. Given the path, the letters form an order-one Markov chain whose dependence acts only between successive homologous positions:

$$\Pr(X_{N_s}, Y_{M_s}\mid\cdots) = \begin{cases}\tilde h(X_{N_s},Y_{M_s}\mid X_{N_{s-1}},Y_{M_{s-1}}) & \varepsilon_s = \varepsilon_{s-1} = M,\\ h(X_{N_s},Y_{M_s}) & \varepsilon_s = M \ne \varepsilon_{s-1},\\ f(X_{N_s}) & \varepsilon_s = I_X,\\ g(Y_{M_s}) & \varepsilon_s = I_Y.\end{cases}$$

Here $f$ and $g$ are probability measures on $\mathcal{A}$, $h$ is a probability measure on $\mathcal{A}^2$, and the context-dependent substitution kernel $\tilde h$ is a stochastic matrix on $\mathcal{A}^2$. The kernel $\tilde h$ is the new ingredient compared with a classical pair HMM. The parameter is $\theta = (\pi, f, g, h, \tilde h)$, with the identifiability requirements $h \ne f\otimes g$, $\tilde h(\cdot\mid c,d) \ne f\otimes g$ for some $c,d$, and $\tilde h \ne h$. The set of all such parameters is $\Theta$, and the coordinates $\theta_k$ of $\theta$ are the entries of $\pi, f, g, h, \tilde h$.

For observed $X_{1:n}$ and $Y_{1:m}$, let $Q_\theta(X_{1:n}, Y_{1:m}) = \Pr_\theta\big(\exists s : Z_s = (n,m);\ X_{1:n}, Y_{1:m}\big)$, summed over all paths from $(0,0)$ to $(n,m)$. Let $w_t(\theta) = \log Q_\theta(X_{1:N_t}, Y_{1:M_t})$ along the true alignment length $t$. Let $\Theta_0$ be the parameters with all coordinates positive, and for $\delta > 0$ let $\Theta_\delta$ be those with all coordinates $\ge \delta$. Write the marginals $h_X(\cdot)=\sum_{a\in\mathcal{A}}h(\cdot,a)$, $h_Y(\cdot)=\sum_{a\in\mathcal{A}}h(a,\cdot)$, $\tilde h_X(\cdot\mid b,c)=\sum_{a\in\mathcal{A}}\tilde h(\cdot,a\mid b,c)$ and $\tilde h_Y(\cdot\mid b,c)=\sum_{a\in\mathcal{A}}\tilde h(a,\cdot\mid b,c)$. Let $\Theta_{\rm marg}\subset\Theta_0$ be the parameters whose $h$ and $\tilde h(\cdot\mid b,c)$ have marginals $f$ and $g$, that is $h_X = f$, $h_Y = g$, $\tilde h_X(\cdot\mid b,c) = f$ and $\tilde h_Y(\cdot\mid b,c) = g$ for all $b,c\in\mathcal{A}$.

The true parameter is $\theta_0 = (\pi_0, f_0, g_0, h_0, \tilde h_0)$. $\mathbb{E}_{\theta_0}$ denotes expectation under $\theta_0$, and "almost surely" refers to the law of the path and the sequences under $\theta_0$. For a parameter $\theta$, $\mathbb{E}_\theta(\varepsilon_1)\in\mathbb{R}^2$ is the mean step of the stationary path under $\theta$.

**Theorem.** Let the true parameter be $\theta_0 \in \Theta_0$. For every $\theta\in\Theta_0$:

1. $t^{-1}w_t(\theta)$ converges almost surely and in $L^1$ to $w(\theta) = \lim_t t^{-1}\mathbb{E}_{\theta_0}w_t(\theta) = \sup_t t^{-1}\mathbb{E}_{\theta_0}w_t(\theta)$;
2. $w(\theta_0) \ge w(\theta)$, with strict inequality if (A) $\mathbb{E}_\theta(\varepsilon_1)$ is not proportional to $\mathbb{E}_{\theta_0}(\varepsilon_1)$, or (B) $\theta_0, \theta\in\Theta_{\rm marg}$ and $f\ne f_0$ or $g\ne g_0$;
3. $\{t^{-1}w_t\}_{t\ge1}$ is uniformly equicontinuous on each $\Theta_\delta$.

## Expansion

Part 1 is a subadditive ergodic argument: $\mathbb{E}\,w_t$ is superadditive in $t$ because concatenating alignments of consecutive blocks gives a lower bound on the summed path probability. Part 2 is a Kullback–Leibler inequality. Identifiability fails only up to the rescaling of the path drift and up to the letter marginals, which conditions (A) and (B) exclude.

## Depends on

- [Joint weight of sequences and an alignment's state path](../align-prob.md)

## Proof depends on

- [Kingman's subadditive ergodic theorem (nonnegative case)](../../../../../Dynamics/ergodic-theory/kingman-s-subadditive-ergodic-theorem/kingman-subadditive.md)

## Sources

- A. Arribas-Gil and C. Matias, "A context dependent pair hidden Markov model for statistical alignment", arXiv:1107.2798 (2011), Section 3, Theorem (thm:consistency), <https://doi.org/10.48550/arXiv.1107.2798>.
