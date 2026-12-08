# Nonexistence of an interior equilibrium

This page concerns a two-patch Rosenzweig–MacArthur prey–predator model in which immobile prey live in two patches and predators disperse toward the patch with stronger predation. It asks whether the coupled system can have an equilibrium with all four populations positive when the predator death rate is high in both patches.

**Model.** Prey $x_i$ (immobile) and predators $y_i$ live in patches $i=1,2$. Predators leave patch $i$ for patch $j$ at a rate proportional to the predation term in patch $j$:

$$
\begin{aligned}
\frac{dx_1}{dt} &= x_1\Big(1-\frac{x_1}{K_1}\Big) - \frac{a_1x_1y_1}{1+x_1},\\
\frac{dy_1}{dt} &= \frac{a_1x_1y_1}{1+x_1} - d_1y_1 + \rho_1\Big(\frac{a_1x_1y_1}{1+x_1}\,y_2 - \frac{a_2x_2y_2}{1+x_2}\,y_1\Big),\\
\frac{dx_2}{dt} &= r x_2\Big(1-\frac{x_2}{K_2}\Big) - \frac{a_2x_2y_2}{1+x_2},\\
\frac{dy_2}{dt} &= \frac{a_2x_2y_2}{1+x_2} - d_2y_2 + \rho_2\Big(\frac{a_2x_2y_2}{1+x_2}\,y_1 - \frac{a_1x_1y_1}{1+x_1}\,y_2\Big),
\end{aligned}
$$

with $r,a_i,K_i,d_i>0$ and dispersal constants $\rho_i\ge 0$. Here $K_i$ is the prey carrying capacity, $a_i$ the predation rate and $d_i$ the predator death rate in patch $i$, and $r$ is the prey growth rate in patch 2. Write $\mu_i=\frac{d_i}{a_i-d_i}$. An interior equilibrium is an equilibrium $(x_1,y_1,x_2,y_2)$ with all four components positive.

**Theorem.** If $\mu_i>K_i$ for $i=1,2$, then there is no interior equilibrium.

## Expansion

The result uses $\limsup x_i\le K_i$ and the fact that predator growth $\frac{a_ix_i}{1+x_i}-d_i$ is negative for $x_i<\mu_i$.

## Sources

- Y. Kang, S. K. Sasmal, K. Messan, *A two-patch prey-predator model with dispersal in predators driven by the strength of predation*, arXiv:1505.03820 (2015). <https://doi.org/10.48550/arXiv.1505.03820> — Theorem 3.5. Published version: Mathematical Biosciences and Engineering 14(4) (2017), 843–880, <https://doi.org/10.3934/mbe.2017046>; the locator refers to the arXiv version.
