# Unique feasible solution of SIR message passing

This page concerns the message-passing equations for a stochastic SIR epidemic on a locally finite graph. It asks when these equations have exactly one solution with values in $[0,1]$, and how regular such a solution is in time.

Let $G = (V, E)$ be a locally finite graph (finite or countable) with neighbourhoods $N_i$. Each individual $i$ is initially infected, susceptible or recovered/vaccinated with probabilities $1 - y_i - z_i$, $z_i$, $y_i$. If infected, $i$ has infectious period $\mu_i$ and makes contact with neighbour $j$ at time $\omega_{ji}$ after its infection, and the contact is infectious if $\omega_{ji} < \mu_i$.

Let $f_{ij}(\tau)$ be the density of the time, measured from $j$'s infection, at which $j$ makes an infectious contact to $i$, that is $f_{ij}(\tau) = h_{ij}(\tau)\,P(\mu_j > \tau \mid \omega_{ij} = \tau)$, where $h_{ij}$ is the density of $\omega_{ij}$. Let $r_i$ be the density of $\mu_i$. The **message-passing system** is

$$F_{i\leftarrow j}(t) = 1 - \int_0^t f_{ij}(\tau)\Bigl(1 - y_j - z_j \prod_{k \in N_j\setminus i} F_{j\leftarrow k}(t - \tau)\Bigr)d\tau,$$

$$S^{(i)}_{\mathrm{mes}}(t) = z_i \prod_{j \in N_i} F_{i\leftarrow j}(t), \qquad R^{(i)}_{\mathrm{mes}}(t) = y_i + \int_0^t r_i(\tau)\bigl[1 - y_i - S^{(i)}_{\mathrm{mes}}(t - \tau)\bigr]d\tau,$$

where $F_{i\leftarrow j}(t)$ approximates the probability that $i$, held in the cavity state (unable to transmit), has received no infectious contact from $j$ by time $t$. A solution is **feasible** when $F_{i\leftarrow j}(t) \in [0,1]$ for all $t \ge 0$, $i \in V$ and $j \in N_i$. Degrees are bounded when $\sup_{i \in V} |N_i| < \infty$. In the condition below, the outer supremum runs over edges $(i,j) \in E$ and the inner one over $\tau \ge 0$.

**Theorem.** If degrees are bounded and $\sup_{(i,j)}\sup_\tau f_{ij}(\tau) < \infty$, there is a unique feasible solution ($F_{i\leftarrow j} \in [0,1]$), and each feasible $F_{i\leftarrow j}$ is continuous and non-increasing.

## Sources

- R. R. Wilkinson, F. G. Ball, K. J. Sharkey, "The relationships between message passing, pairwise, Kermack–McKendrick and stochastic SIR epidemic models", Journal of Mathematical Biology (2017), Section 2, Eqs. (1)–(6), Section 2.1, Theorem 1, <https://doi.org/10.1007/s00285-017-1123-8>, PMCID PMC5641366.
