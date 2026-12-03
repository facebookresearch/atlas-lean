# Elasticities of optimal peak warming

On the domain where $\rho, n, \eta, g, \phi, \zeta, \gamma > 0$ and $a = \rho - n + (\eta - 1)g > 0$, let

$$
T_0^\ast(\rho, n, \eta, g, \phi, \zeta, \gamma) = \frac{a\,\phi}{\zeta\gamma}
$$

be the [peak warming of the model without delay](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md). For $\varepsilon > 0$ with $\rho - n + \varepsilon > 0$, let $T^\ast = \frac{\rho - n + \varepsilon}{\varepsilon}\, T_0^\ast$ be the peak warming of the model with delay. For a positive function $F$ and a positive variable $x$, write $\mathcal E_x F = (x/F)\,\partial F/\partial x$ for the point elasticity.

**Theorem.**

1. $\mathcal E_\rho T_0^\ast = \rho/a > 0$, $\mathcal E_n T_0^\ast = -n/a < 0$, $\mathcal E_\eta T_0^\ast = \eta g/a > 0$, $\mathcal E_g T_0^\ast = (\eta - 1)g/a$, $\mathcal E_\phi T_0^\ast = 1$, $\mathcal E_\zeta T_0^\ast = -1$ and $\mathcal E_\gamma T_0^\ast = -1$. In particular $\mathcal E_g T_0^\ast > 0$ if and only if $\eta > 1$, and $\mathcal E_\eta T_0^\ast - \mathcal E_g T_0^\ast = g/a$.
2. $T_0^\ast$ and $T^\ast$ do not depend on the slope $\varphi$ of the marginal abatement cost.
3. For the model with delay, $\mathcal E_\rho T^\ast = \rho/a + \rho/(\rho - n + \varepsilon)$ and $\mathcal E_n T^\ast = -n/a - n/(\rho - n + \varepsilon)$. The elasticities with respect to $\eta$, $g$, $\phi$, $\zeta$ and $\gamma$ are those of part 1.

**Proof.** *Part 1.* $T_0^\ast$ is the product of $a$, $\phi$, $\zeta^{-1}$ and $\gamma^{-1}$. Elasticities of a product add, and the elasticity of $x^k$ with respect to $x$ is $k$, which gives the values for $\phi$, $\zeta$ and $\gamma$. For the other parameters, $\mathcal E_x T_0^\ast = \mathcal E_x a = (x/a)\,\partial a/\partial x$. Here $\partial a/\partial\rho = 1$, $\partial a/\partial n = -1$, $\partial a/\partial\eta = g$ and $\partial a/\partial g = \eta - 1$. The signs follow from $\rho, n, \eta, g, a > 0$. The difference is $(\eta g - (\eta - 1)g)/a = g/a$.

*Part 2.* Neither formula contains $\varphi$.

*Part 3.*

$$
\log T^\ast = \log(\rho - n + \varepsilon) - \log\varepsilon + \log T_0^\ast.
$$

The factor $(\rho - n + \varepsilon)/\varepsilon$ depends on $\rho$ and $n$ only, with elasticities $\rho/(\rho - n + \varepsilon)$ and $-n/(\rho - n + \varepsilon)$.

The source tabulates part 1 for its approximation (29), which is $T_0^\ast$ (its Table 3). The elasticity with respect to $g$ vanishes at $\eta = 1$ and is positive exactly when $\eta > 1$.

## Depends on

- [Peak warming when warming responds instantly to cumulative emissions](peak-warming-when-warming-responds-instantly-to-cumulative-emissions.md)

## Proof depends on

None.

## Sources

- S. Dietz and F. Venmans, "Cumulative carbon emissions and economic policy: in search of general principles", *Journal of Environmental Economics and Management* 96:108–129, 2019, <https://doi.org/10.1016/j.jeem.2019.04.003>; published version (open access) hosted by the authors' institution: Table 3 and the discussion of the elasticities of peak warming, printed pp. 117–118.
