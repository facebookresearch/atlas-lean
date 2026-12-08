# Global stability of the EFEIOD steady state

This page asks whether the excluded flow of extended interacting objects with drop-off (EFEIOD), and its interaction-free special case the RFMEOD, settles to the same steady state from every initial reader density in its state space $H$.

**Model (RFMEOD).** A chain of $n$ sites is traversed left to right by particles of size $\ell$, a particle being located at the site of its leftmost end (its *reader*). Let $x_i(t) \in [0,1]$ be the reader density at site $i$ and $y_i = x_{i-\ell+1} + \dots + x_i$ the coverage density (with $x_j = 0$ for $j \le 0$ and $y_i = 0$ for $i > n$). With hopping rates $\lambda_0,\dots,\lambda_n > 0$ and drop-off rates $\alpha_1,\dots,\alpha_n \ge 0$, set

$$f_0 = \lambda_0(1 - y_\ell), \qquad f_i = \lambda_i x_i(1 - y_{i+\ell}) \;(1 \le i \le n-1), \qquad f_n = \lambda_n x_n, \qquad g_i = \alpha_i x_i,$$

and

$$\dot x_i = f_{i-1}(x) - f_i(x) - g_i(x_i), \qquad i = 1,\dots,n.$$

This is the interaction-free case $q = r = 1$ of the extended model EFEIOD, in which the factors $q$ and $r$ scale the rates of forming and breaking contacts with neighbouring particles.

**State space.** Let $P$ be the $n \times n$ lower-triangular matrix with ones on the main diagonal and the $\ell - 1$ subdiagonals below it, so $(Px)_i = y_i$, and $H = \{x \in [0,1]^n : Px \in [0,1]^n\}$. Write $x(t, a)$ for the solution at time $t$ with initial condition $x(0) = a$ and $\mathrm{int}(H)$ for the interior of $H$. A *steady state* is a point $e$ at which $\dot x = 0$.

**Theorem.** For $q, r > 0$, in particular for the RFMEOD, there is a unique steady state $e \in \mathrm{int}(H)$ and $\lim_{t \to \infty} x(t, a) = e$ for every initial condition $a \in H$.

## Sources

- A. Jain, A. K. Gupta, "Modeling transport of extended interacting objects with drop-off phenomenon", PLoS ONE 17 (2022) e0267858, Theorem 1, <https://doi.org/10.1371/journal.pone.0267858>, PMCID PMC9060384.
