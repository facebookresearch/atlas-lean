# Slatkin's cline length and Nagylaki's critical pocket size theorem

This node covers M. Slatkin's characteristic length scale of a genetic cline (1973) and T. Nagylaki's critical pocket size theorem (1975) for spatial migration–selection balance. Consider an allele frequency $p(t, x) \in [0, 1]$ evolving under the diffusion approximation of migration with variance $\sigma^2$ and spatially varying selection $s g(x)$:

$$
\frac{\partial p}{\partial t} = \frac{\sigma^2}{2}\,\Delta p + s\, g(x)\, p(1 - p),
$$

where the allele is favored inside a habitat pocket $\Omega$ ($g(x) = +1$ on $|x| < L/2$) and disfavored outside ($g(x) = -\alpha^2 < 0$ on $|x| > L/2$). Slatkin identified the characteristic spatial scale $\ell_c = \sigma / \sqrt{s}$ below which gene flow swamps local environmental heterogeneity. Nagylaki proved the exact bifurcation threshold for maintaining a nontrivial spatially localized cline: in one dimension a stable cline exists if and only if the dimensionless pocket width exceeds the critical value

$$
\frac{L}{\ell_c} > \sqrt{2}\,\arctan(\alpha)
$$

(with analogous Bessel-function critical radii in two and three dimensions).

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Derivation and boundary-value formulation of the stationary Fisher–Haldane–Slatkin–Nagylaki migration–selection PDE $\frac{\sigma^2}{2} \Delta p + s g(x) p(1-p) = 0$ on $\mathbb{R}^d$.
2. Linearized Sturm–Liouville eigenvalue analysis around $p \equiv 0$ for the step-function pocket $g(x) = 1_{|x|<L/2} - \alpha^2 1_{|x|>L/2}$, yielding the exact 1D threshold $L_c = \frac{\sigma}{\sqrt{s}} \sqrt{2} \arctan(\alpha)$ (under standard scaling).
3. Proof of existence, uniqueness, and global stability of a nontrivial monotone cline above the critical pocket size and global extinction of the locally favored allele below it.
4. Extension to spherical pockets in $d = 2, 3$ and dominance effects.

## Sources

- M. Slatkin, "Gene flow and selection in a cline", *Genetics* 75 (1973), 733–756.
- T. Nagylaki, "Conditions for the existence of clines", *Genetics* 80 (1975), 595–615.
