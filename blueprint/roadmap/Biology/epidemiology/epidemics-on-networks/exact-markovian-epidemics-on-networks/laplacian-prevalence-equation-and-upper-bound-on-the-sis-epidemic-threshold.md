# Laplacian prevalence equation and upper bound on the SIS epidemic threshold

**Model.** On a graph $G$ with $N$ nodes, adjacency matrix $A = (a_{kj})$, degrees $d_1, \dots, d_N$, link set $\mathcal{L}$ and Laplacian $Q = \Delta - A$ with $\Delta = \mathrm{diag}(d_1, \dots, d_N)$, run the Markovian SIR process: each infected node infects each susceptible neighbour at rate $\beta$ and is removed at rate $\delta$. The SIS process is the same except that cured nodes become susceptible again. Let $\tau = \beta/\delta$ be the effective infection rate and $t^* = \delta t$ the rescaled time. With $Y_j \in \{S, I, R\}$ the state of node $j$, the exact SIR equations are

$$
\frac{d\Pr[Y_j = I]}{dt} = \mathbb{E}\Big[-\delta 1_{\{Y_j = I\}} + 1_{\{Y_j = S\}}\,\beta\sum_{k=1}^Na_{kj}1_{\{Y_k = I\}}\Big], \qquad \frac{d\Pr[Y_j = R]}{dt} = \delta\Pr[Y_j = I],
$$

and the SIS equation has the same form with $1_{\{X_j = S\}} = 1 - 1_{\{X_j = I\}}$.

**Theorem 1 (prevalence as a Laplacian quadratic form).** Let $w_I = (1_{\{Y_1=I\}}, \dots, 1_{\{Y_N=I\}})$, define $w_R$ similarly, and let $y_I = \frac1N\sum_j\Pr[Y_j = I]$ be the average fraction of infected nodes. For SIR,

$$
\frac{dy_I}{dt^*} = -y_I + \frac{\tau}{N}\,\mathbb{E}\left[w_I^{T}Qw_I - w_I^{T}Aw_R\right],
$$

and for SIS, writing tildes for the SIS quantities,

$$
\frac{d\tilde y_I}{dt^*} = -\tilde y_I + \frac{\tau}{N}\,\mathbb{E}\left[\tilde w_I^{T}Q\tilde w_I\right].
$$

Since $w^{T}Qw = \sum_{(k,l)\in\mathcal{L}}(w_k - w_l)^2$ counts the links joining an infected node to a non-infected node, and $w_I^{T}Aw_R$ counts the infected–recovered links, the prevalence is driven only by infected–susceptible links. At the maximum of $y_I$ (or in the SIS metastable state) the derivative vanishes, so the maximal prevalence is $y_{I\max} = \frac{\tau}{N}\,\mathbb{E}[w_I^{T}Qw_I - w_I^{T}Aw_R]$, i.e. $\frac{\tau}{N}$ times the expected number of links joining an infected node to a susceptible one (for SIS, to a non-infected one). For a $d$-regular graph this reduces to an explicit expression in the spectral radius.

**Theorem 2 (upper bound on the SIS threshold).** Let

$$
\varepsilon_G = \lim_{\tilde y_I\downarrow0}\max_{(k,l)\in\mathcal{L}}\Pr[X_k = I \mid X_l = I]
$$

be the largest conditional infection probability across a link at the onset of infection. Here, as in the source (proof of Theorem 2, Eq. (15)), $\tau_c$ is the value of $\tau$ at which the metastable prevalence $\tilde y_I$ tends to $0$, with $\tau_c^{-1} = \lim_{\tilde y_I \to 0} \mathbb{E}[\tilde w_I^{T}Q\tilde w_I]/(N\tilde y_I)$; $\varepsilon_G$ is taken along the same states. Then the SIS epidemic threshold satisfies

$$
\tau_c \le \frac{1}{d_{\min}(1 - \varepsilon_G)}.
$$

Together with the general lower bound $\tau_c \ge 1/\lambda_1$, where $\lambda_1$ is the spectral radius of $A$ and $1/\lambda_1$ is the first-order mean-field threshold, this brackets the exact threshold: $1/\lambda_1 \le \tau_c \le 1/(d_{\min}(1 - \varepsilon_G))$. The bracket need not be tight, even for regular graphs and large $N$: on the cycle $C_N$ ($d_{\min} = \lambda_1 = 2$) the SIS process is the one-dimensional contact process, whose threshold is about $1.649$, not $1/2$, so $\varepsilon_G$ does not vanish there and the upper bound does not approach $1/d_{\min}$.

## Depends on

- [Spectral radius and die-out of SIS epidemics on graphs](../../stochastic-epidemic-models/sis-extinction-times-on-finite-graphs/prob-ne-empty-le.md)

## Expansion

Summing the node equations over $j$ and splitting $\Pr[Y_j = S, Y_k = I] = \Pr[Y_k = I] - \Pr[Y_j = I, Y_k = I] - \Pr[Y_j = R, Y_k = I]$, the three contributions become $\mathbb{E}[w_I^{T}\Delta w_I]$ (each infected node counted with its degree), $-\mathbb{E}[w_I^{T}Aw_I]$ and $-\mathbb{E}[w_I^{T}Aw_R]$. Combining the first two with $\Delta - A = Q$ gives Theorem 1. For Theorem 2, set $d\tilde y_I/dt^* = 0$ in the SIS identity, which gives $\tau^{-1} = \mathbb{E}[\tilde w_I^{T}Q\tilde w_I]/(N\tilde y_I)$. The Laplacian property $w^{T}Qw = \sum_{l\in\mathcal{L}}(w_{l^+} - w_{l^-})^2$ turns the numerator into $\sum_i\Pr[X_i = I]\sum_ja_{ij}\Pr[X_j = S \mid X_i = I]$. The mediant inequality $\min_k a_k/q_k \le \sum a_k/\sum q_k$ then gives $\tau^{-1} \ge \min_i\sum_ja_{ij}\Pr[X_j = S \mid X_i = I] \ge d_{\min}\min_{(k,l)\in\mathcal{L}}\Pr[X_k = S \mid X_l = I]$. Letting the prevalence tend to $0$ (the threshold regime) turns the last factor into $1 - \varepsilon_G$, and inverting gives the bound.

## Sources

- Piet Van Mieghem, "Exact Markovian SIR and SIS epidemics on networks and an upper bound for the epidemic threshold", arXiv:1402.1731 (2014), Section 2 (governing equations), Section 4 (lower bound, Theorem 1 and Theorem 2), Appendix (proofs of Theorems 1–2), <https://doi.org/10.48550/arXiv.1402.1731>. Published version: Piet Van Mieghem, Faryad Darabi Sahneh, Caterina Scoglio, "An upper bound for the epidemic threshold in exact Markovian SIR and SIS epidemics on networks", 53rd IEEE Conference on Decision and Control (CDC 2014), 6228–6233, <https://doi.org/10.1109/CDC.2014.7040365>; locators above refer to the arXiv version.
- Romualdo Pastor-Satorras, Claudio Castellano, Piet Van Mieghem, Alessandro Vespignani, "Epidemic processes in complex networks", Reviews of Modern Physics 87 (2015), 925–979, Section II.C (threshold of the one-dimensional contact process), <https://doi.org/10.1103/RevModPhys.87.925>.
