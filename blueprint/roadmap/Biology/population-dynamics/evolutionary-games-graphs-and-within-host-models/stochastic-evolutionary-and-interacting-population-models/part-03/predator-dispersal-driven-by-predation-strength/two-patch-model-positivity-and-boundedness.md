# Two-patch model: positivity and boundedness

This page concerns a two-patch Rosenzweig–MacArthur prey–predator model in which immobile prey live in two patches and predators move between the patches at rates driven by the strength of predation. It asks whether solutions that start with nonnegative populations stay nonnegative and bounded.

**Model.** Prey $x_i$ (immobile) and predators $y_i$ live in patches $i=1,2$. Predators leave patch $i$ for patch $j$ at a rate proportional to the predation term in patch $j$:

$$
\begin{aligned}
\frac{dx_1}{dt} &= x_1\Big(1-\frac{x_1}{K_1}\Big) - \frac{a_1x_1y_1}{1+x_1},\\
\frac{dy_1}{dt} &= \frac{a_1x_1y_1}{1+x_1} - d_1y_1 + \rho_1\Big(\frac{a_1x_1y_1}{1+x_1}\,y_2 - \frac{a_2x_2y_2}{1+x_2}\,y_1\Big),\\
\frac{dx_2}{dt} &= r x_2\Big(1-\frac{x_2}{K_2}\Big) - \frac{a_2x_2y_2}{1+x_2},\\
\frac{dy_2}{dt} &= \frac{a_2x_2y_2}{1+x_2} - d_2y_2 + \rho_2\Big(\frac{a_2x_2y_2}{1+x_2}\,y_1 - \frac{a_1x_1y_1}{1+x_1}\,y_2\Big),
\end{aligned}
$$

with $r,a_i,K_i,d_i>0$ and dispersal constants $\rho_i\ge 0$. Here $K_i$ is the prey carrying capacity, $a_i$ the predation rate and $d_i$ the predator death rate in patch $i$, and $r$ is the prey growth rate in patch 2. $\mathbb R_+^4$ is the set of states $(x_1,y_1,x_2,y_2)$ with all four components nonnegative.

**Theorem.** For this model, $\mathbb R_+^4$ is positively invariant, solutions are bounded and $\limsup_{t\to\infty}x_i(t)\le K_i$ for $i=1,2$.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorem 2.1. Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; the locator refers to the arXiv version.
