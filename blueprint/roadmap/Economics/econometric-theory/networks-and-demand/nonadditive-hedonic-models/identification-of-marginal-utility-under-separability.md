# Identification of the marginal utility function from one hedonic market

In the [hedonic model](hedonic-equilibrium-model.md):

**Theorem.**

1. (What one market reveals) The marginal utility is identified on the surface $\{(z, x, \varepsilon) : z = s(x, \varepsilon)\}$, where $U_z(s(x, \varepsilon), x, \varepsilon) = P_z(s(x, \varepsilon))$. If $x = (x_1, x_2)$ and $U_{zz} - P_{zz} \ne 0$ in equilibrium, then

    $$
    \frac{U_{zx_1}(z, x_1, x_2, \varepsilon)}{U_{zx_2}(z, x_1, x_2, \varepsilon)} = \frac{\partial s(x_1, x_2, \varepsilon)/\partial x_1}{\partial s(x_1, x_2, \varepsilon)/\partial x_2}\Bigg|_{s(x_1, x_2, \varepsilon) = z},
    $$

which is identified.
2. (Observable scales) Write $x = (x_1, x_2) \in \tilde X_1 \times \tilde X_2$ ($\tilde X_2$ possibly empty) and suppose

    $$
    U_z(z, x_1, x_2, \varepsilon) = m(q(z, x_1), x_2, \varepsilon)
    $$

for an unknown continuously differentiable $m : \mathbb{R} \times \tilde X_2 \times \tilde E \to \mathbb{R}$, strictly decreasing in its last argument, and a known continuously differentiable $q : \tilde Z \times \tilde X_1 \to \mathbb{R}$, and that the distribution $F_\varepsilon$ is known. For $(x_2, \varepsilon) \in \tilde X_2 \times \tilde E$ let $\tilde Q(x_2, \varepsilon) = \{t \in \mathbb{R} : q(s(x_1, x_2, \varepsilon), x_1) = t \text{ for some } x_1 \in \tilde X_1\}$. Then $U_z(z, x_1, x_2, \varepsilon)$ is identified at every $(z, x_1, x_2, \varepsilon)$ with $(x_2, \varepsilon) \in \tilde X_2 \times \tilde E$ and $q(z, x_1) \in \tilde Q(x_2, \varepsilon)$.

Without restrictions, a single market cannot trace out $U_z$ on its whole domain, because equilibrium ties $z$ to $(x, \varepsilon)$ through $s$: this is the nonparametric form of the Brown–Rosen nonidentification result. The separability restriction in part 2 lets variation in $x_1$ move the index $q(z, x_1)$ while $(x_2, \varepsilon)$ stays fixed.

## Depends on

- [Worker side of a competitive hedonic equilibrium with nonadditive heterogeneity](hedonic-equilibrium-model.md)

## Proof depends on

- [Quantile representation of a normalized nonadditive function](../../nonseparable-and-quantile-models/nonadditive-random-functions/quantile-representation-of-nonadditive-functions.md): part 1 of that theorem, applied to $z = s(x, \varepsilon)$ with $\varepsilon$ independent of $x$ and $s$ strictly increasing in $\varepsilon$, gives $s(x, \varepsilon) = F^{-1}_{z \mid x}(F_\varepsilon(\varepsilon))$, which identifies $s$ when $F_\varepsilon$ is known (the source's Appendix A cites Matzkin, 1999 and 2003, for this step).

The rest is the source's argument: given $t_1 \in \tilde Q(x_2, \varepsilon)$, pick $x_1^*$ with $q(s(x_1^*, x_2, \varepsilon), x_1^*) = t_1$; the first-order condition gives $m(t_1, x_2, \varepsilon) = P_z(s(x_1^*, x_2, \varepsilon))$, hence $U_z(z, x, \varepsilon) = m(q(z, x_1), x_2, \varepsilon)$ for every $z$ with $q(z, x_1) = t_1$. Part 1 differentiates the first-order condition in $x_1$ and $x_2$ and divides, using $U_{zz} - P_{zz} \ne 0$.

## Sources

- J. J. Heckman, R. L. Matzkin and L. Nesheim, "Nonparametric identification and estimation of nonadditive hedonic models", *Econometrica* 78(5):1569–1591, 2010, <https://doi.org/10.3982/ECTA6388>: Section 3.1 (the nonidentification result and equation (3.1)), Section 3.2 with equation (3.2), and Section 3.3.1 with Theorem 3.1.
