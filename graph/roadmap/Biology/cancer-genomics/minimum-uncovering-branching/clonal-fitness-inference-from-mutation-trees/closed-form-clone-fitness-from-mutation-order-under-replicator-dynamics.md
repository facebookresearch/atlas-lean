# Closed-form clone fitness from mutation order under replicator dynamics

**Model.** A tumour mutation tree $T$ has nodes $0, 1, \dots, n$, where $0$ is the normal clone and node $i \ge 1$ is created from its parent $p_i$ by a mutation at time $t_i$. Between mutation events the relative clone abundances $x = (x_0, \dots, x_n)$ follow the [replicator equation](../../../population-dynamics/replicator-dynamics-and-evolutionary-stability/replicator-dynamics/is-solution.md) with constant fitnesses,

$$\dot x_k = f_k x_k - x_k \sum_{l} f_l x_l,$$

and at time $t_i$ a fraction $\varepsilon \ll 1$ of clone $p_i$ becomes clone $i$. Cells are sampled at time $t_{n+1}$ with observed clone counts $a_0, \dots, a_n > 0$ (multinomial given $x(t_{n+1})$; positivity is needed for the logarithms below). In the source's likelihood model (Eq. (4)), ordering the events as $\sigma_1, \dots, \sigma_n$ with $\sigma_{n+1} = n+1$ (sampling), each consecutive interval $t_{\sigma_{j+1}} - t_{\sigma_j}$ ($j = 1, \dots, n$) contributes a time factor $\mathrm{Pois}(t_{\sigma_{j+1}} - t_{\sigma_j};\, 1/\theta_{\sigma_j})$ of mean $1/\theta_{\sigma_j}$, while the mutation rates $\theta_1, \dots, \theta_n$ are independent normal with mean $\theta > 0$ and standard deviation $\nu > 0$ (hence maximized at $\theta_i = \theta$); the time and rate likelihoods are the products of these factors, and the normal clone has fitness $f_0 = 1$. To avoid continuous search over the joint maximum-likelihood objective (Eq. (5)), the source introduces a heuristic mean-spacing surrogate (Eq. (6)) that sets each inter-event interval to the Poisson mean $1/\theta_{\sigma_j}$ (note that a Poisson variable of mean $1/\theta$ is supported on $\mathbb Z_{\ge 0}$, so $1/\theta$ need not lie in its support or maximize the Poisson probability).

**Two-clone reduction.** For any two clones $i, j$, the relative abundance $y_i = x_i / (x_i + x_j)$ again obeys a two-type replicator equation, so if $y_i = \varepsilon$ at time $0$,

$$y_i(t) = \frac{\varepsilon e^{f_i t}}{(1 - \varepsilon) e^{f_j t} + \varepsilon e^{f_i t}}.$$

**Proposition (mean-spacing approximation, Proposition 1).** Fix an order $\mu$ of the mutation events compatible with $T$ (ancestors first), with $\mu_i$ the position of event $i$. Ignoring the discontinuities caused by later births, the source's heuristic mean-spacing approximation to the partial-likelihood surrogate (Eq. (6), product of the time, rate and abundance likelihoods) estimates the rates, times and fitnesses as

$$\theta_i = \theta, \qquad t_i = \frac{\mu_i - 1}{\theta}, \qquad t_{n+1} = \frac{n}{\theta},$$

$$f_i = 1 - \theta \sum_{j \in A_i \setminus \{0\}} \frac{1}{n - \mu_j + 1} \log\!\left(\frac{\varepsilon}{1 - \varepsilon} \cdot \frac{a_{p_j}}{a_j}\right), \qquad i = 1, \dots, n,$$

where $A_i$ is the set of ancestors of $i$ including $i$. The heuristic then replaces the joint maximum-likelihood problem (Eq. (5)) by a discrete search over compatible orders $\mu$ maximizing the remaining mutation log-likelihood $\sum_{j=1}^n \log x_{p_j}(t_j)$ (Eq. (13)) evaluated at these estimated times and fitnesses, a single-machine scheduling problem with precedence constraints given by $T$.

## Expansion

The normal rate factors are maximized at $\theta_i = \theta$, and the source's heuristic mean-spacing approximation sets each consecutive interval equal to the Poisson mean $1/\theta_{\sigma_j} = 1/\theta$ with $t_{\sigma_1} = 0$, giving $t_i = (\mu_i - 1)/\theta$ and $t_{n+1} = n/\theta$ (this is a surrogate estimate for Eq. (6), not an exact maximizer of the discrete Poisson likelihood, since $1/\theta$ need not be an integer). The multinomial factor is maximized when $x_i(t_{n+1}) = a_i / \sum_l a_l$, which implies $y_i(t_{n+1}) = a_i / (a_i + a_{p_i})$ for each clone and its parent. Inserting the two-clone solution with elapsed time $t_{n+1} - t_i = (n - \mu_i + 1)/\theta$ gives

$$f_{p_i} - f_i = \frac{\theta}{n - \mu_i + 1} \log\!\left(\frac{\varepsilon}{1 - \varepsilon} \cdot \frac{a_{p_i}}{a_i}\right),$$

and summing these differences along the path from the root, with $f_0 = 1$, gives the formula. The two-clone reduction holds because $\dot y_i = y_i (1 - y_i)(f_i - f_j)$ depends only on $f_i - f_j$.

Statement prerequisites:

- [Solution of the replicator equation](../../../population-dynamics/replicator-dynamics-and-evolutionary-stability/replicator-dynamics/is-solution.md)

## Sources

- P. Skums, V. Tsyvina and A. Zelikovsky, "Inference of clonal selection in cancer populations using single-cell sequencing data", Bioinformatics 35 (2019), i398–i407, Eqs. (2)–(13) and Proposition 1. <https://doi.org/10.1093/bioinformatics/btz392> PMCID: PMC6612866.
