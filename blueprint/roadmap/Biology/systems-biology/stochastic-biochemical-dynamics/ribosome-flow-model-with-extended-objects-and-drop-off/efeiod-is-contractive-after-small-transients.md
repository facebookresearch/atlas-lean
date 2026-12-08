# EFEIOD is contractive after small transients

This page concerns how the distance between two trajectories of the excluded flow of extended interacting objects with drop-off (EFEIOD), and of its special case the RFMEOD, evolves in time when both start in the state space $H$, with the distance measured in the $L_1$ norm.

**Model (RFMEOD).** A chain of $n$ sites is traversed left to right by particles of size $\ell$, a particle being located at the site of its leftmost end (its *reader*). Let $x_i(t) \in [0,1]$ be the reader density at site $i$ and $y_i = x_{i-\ell+1} + \dots + x_i$ the coverage density (with $x_j = 0$ for $j \le 0$ and $y_i = 0$ for $i > n$). With hopping rates $\lambda_0,\dots,\lambda_n > 0$ and drop-off rates $\alpha_1,\dots,\alpha_n \ge 0$, set

$$f_0 = \lambda_0(1 - y_\ell), \qquad f_i = \lambda_i x_i(1 - y_{i+\ell}) \;(1 \le i \le n-1), \qquad f_n = \lambda_n x_n, \qquad g_i = \alpha_i x_i,$$

and

$$\dot x_i = f_{i-1}(x) - f_i(x) - g_i(x_i), \qquad i = 1,\dots,n.$$

This is the interaction-free case $q = r = 1$ of the extended model EFEIOD, in which the factors $q$ and $r$ scale the rates of forming and breaking contacts with neighbouring particles.

**State space.** Let $P$ be the $n \times n$ lower-triangular matrix with ones on the main diagonal and the $\ell - 1$ subdiagonals below it, so $(Px)_i = y_i$, and $H = \{x \in [0,1]^n : Px \in [0,1]^n\}$. Write $x(t, a)$ for the solution at time $t$ with initial condition $x(0) = a$, and $|z|_1 = |z_1| + \dots + |z_n|$ for the $L_1$ norm. For $\tau > 0$ and $\epsilon > 0$, the system is *contractive in the $L_1$ norm after transient $\tau$, with overshoot $1 + \epsilon$*, if there is $c = c(\tau, \epsilon) > 0$ such that $|x(t+\tau, a) - x(t+\tau, b)|_1 \le (1+\epsilon)\exp(-tc)\,|a - b|_1$ for all $t \ge 0$ and all $a, b \in H$.

**Proposition.** For $q, r > 0$, in particular for the RFMEOD, the system is contractive in the $L_1$ norm after any transient $\tau > 0$, with overshoot $1 + \epsilon$, for every $\epsilon > 0$.

## Sources

- A. Jain, A. K. Gupta, "Modeling transport of extended interacting objects with drop-off phenomenon", PLoS ONE 17 (2022) e0267858, Proposition 3, <https://doi.org/10.1371/journal.pone.0267858>, PMCID PMC9060384.
