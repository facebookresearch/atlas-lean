# Invariant state space with repelling boundary

This page concerns the state space of the excluded flow of extended interacting objects with drop-off (EFEIOD) and of its special case, the ribosome flow model of extended objects with drop-off (RFMEOD): on which set of reader densities does the dynamics evolve, and what do trajectories do at the boundary of that set?

**Model (RFMEOD).** A chain of $n$ sites is traversed left to right by particles of size $\ell$, a particle being located at the site of its leftmost end (its *reader*). Let $x_i(t) \in [0,1]$ be the reader density at site $i$ and $y_i = x_{i-\ell+1} + \dots + x_i$ the coverage density (with $x_j = 0$ for $j \le 0$ and $y_i = 0$ for $i > n$). With hopping rates $\lambda_0,\dots,\lambda_n > 0$ and drop-off rates $\alpha_1,\dots,\alpha_n \ge 0$, set

$$f_0 = \lambda_0(1 - y_\ell), \qquad f_i = \lambda_i x_i(1 - y_{i+\ell}) \;(1 \le i \le n-1), \qquad f_n = \lambda_n x_n, \qquad g_i = \alpha_i x_i,$$

and

$$\dot x_i = f_{i-1}(x) - f_i(x) - g_i(x_i), \qquad i = 1,\dots,n.$$

This is the interaction-free case $q = r = 1$ of the extended model EFEIOD, in which the factors $q$ and $r$ scale the rates of forming and breaking contacts with neighbouring particles.

**State space.** Let $P$ be the $n \times n$ lower-triangular matrix with ones on the main diagonal and the $\ell - 1$ subdiagonals below it, so $(Px)_i = y_i$, and $H = \{x \in [0,1]^n : Px \in [0,1]^n\}$. Write $x(t, a)$ for the solution at time $t$ with initial condition $x(0) = a$, $\partial H$ for the boundary and $\mathrm{int}(H)$ for the interior of $H$. The set $H$ is *forward invariant* if $x(t, a) \in H$ for all $t \ge 0$ and all $a \in H$.

**Proposition.** For the EFEIOD, in particular for the RFMEOD, $H$ is compact, convex and forward invariant, and trajectories from $\partial H$ enter the interior of $H$ immediately.

## Sources

- A. Jain, A. K. Gupta, "Modeling transport of extended interacting objects with drop-off phenomenon", PLoS ONE 17 (2022) e0267858, Propositions 1–2, <https://doi.org/10.1371/journal.pone.0267858>, PMCID PMC9060384.
