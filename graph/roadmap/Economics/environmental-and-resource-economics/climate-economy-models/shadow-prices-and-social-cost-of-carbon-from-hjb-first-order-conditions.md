# Shadow prices and the social cost of carbon from the HJB first-order conditions

Consider the [stochastic climate–economy model with reserves and damages](stochastic-climate-economy-with-reserves-and-damages.md) and its Hamilton–Jacobi–Bellman equation, with state $x = (k, r, d, f, z)$ for $(\log K, \log R, \log D, F, Z)$ and realized actions $a = (i, j, e)$ for $(I/K, J/K, E/R)$. In the source's state equation the actions enter the drift $\mu_X(x, a)$ only through the terms $\zeta_K(z) + \phi_0\log(1 + \phi_1 i) - |\sigma_K|^2/2$ in $d\log K$, $-e + \psi_0\, \exp(\psi_1(k - r)) j^{\psi_1} - |\sigma_R|^2/2$ in $d\log R$, $e \exp(r)$ in $dF$ (since $E = e \exp(r)$; here $e$ is the action, and $\exp$ the exponential), and $\big(\Gamma'(\beta f)\beta + \zeta_D(z) \cdot (1, 0)\big) e \exp(r)$ in $d\log D$, the last taken from the source's equation for the damage dynamics. So, at a state $x$ where $V$ is differentiable, the part of the maximand in the HJB equation that depends on $a$ is

$$
\Psi(a) = \delta(1-\kappa)\log(\alpha - i - j) + \delta\kappa\log e + \phi_0 V_k \log(1 + \phi_1 i) + V_r\big({-e} + \psi_0 \exp(\psi_1(k - r)) j^{\psi_1}\big) + V_f\, e \exp(r) + V_d \big(\Gamma'(\beta f)\beta + \zeta_D(z)\cdot(1,0)\big) e \exp(r),
$$

on the actions with $\alpha - i - j > 0$, $1 + \phi_1 i > 0$, $j > 0$ and $e > 0$, where $V_k, V_r, V_d, V_f$ are the partial derivatives of $V$ at $x$.

Following the source, define at such a state the relative prices of capital and of reserves and the social cost of carbon by

$$
\pi = V_k \frac{\alpha - i - j}{\delta(1 - \kappa)}, \qquad \rho = V_r \frac{\alpha - i - j}{\delta(1 - \kappa)}, \qquad \mathrm{scc} = \frac{\delta\kappa}{e \exp(r)} \cdot \frac{\alpha - i - j}{\delta(1 - \kappa)},
$$

the marginal rates of substitution of capital, reserves and emissions $E$ for consumption, evaluated at an action $a = (i, j, e)$.

**Theorem.** Suppose that $V_d = \kappa - 1$ at $x$, as in the source's guess-and-verify solution, and that $a^\ast = (i^\ast, j^\ast, e^\ast)$ is an action in the domain above at which the partial derivatives of $\Psi$ in $i$, $j$ and $e$ vanish (the source's first-order conditions). Then, at $a^\ast$,

$$
\pi = \frac{1 + \phi_1 i^\ast}{\phi_0\phi_1}, \qquad \rho = \frac{(j^\ast)^{1 - \psi_1}\, \exp(\psi_1(r - k))}{\psi_0\psi_1},
$$

$$
\mathrm{scc} = \Big[\frac{V_r}{\exp(r)} - V_f + (1 - \kappa)\big(\Gamma'(\beta f)\beta + \zeta_D(z)\cdot(1, 0)\big)\Big]\frac{\alpha - i^\ast - j^\ast}{\delta(1 - \kappa)}.
$$

**Proof.** The three partial derivatives of $\Psi$ are

$$
\frac{\partial\Psi}{\partial i} = -\frac{\delta(1-\kappa)}{\alpha - i - j} + \frac{\phi_0\phi_1 V_k}{1 + \phi_1 i}, \qquad \frac{\partial\Psi}{\partial j} = -\frac{\delta(1-\kappa)}{\alpha - i - j} + V_r\, \psi_0\psi_1\, \exp(\psi_1(k - r)) j^{\psi_1 - 1},
$$

$$
\frac{\partial\Psi}{\partial e} = \frac{\delta\kappa}{e} - V_r + V_f\, \exp(r) + (\kappa - 1)\big(\Gamma'(\beta f)\beta + \zeta_D(z)\cdot(1,0)\big) \exp(r),
$$

using $V_d = \kappa - 1$. Setting the first to zero at $a^\ast$ and multiplying by

$$
(\alpha - i^\ast - j^\ast)(1 + \phi_1 i^\ast)/(\delta(1-\kappa)\phi_0\phi_1)
$$

gives the formula for $\pi$; setting the second to zero and multiplying by

$$
(\alpha - i^\ast - j^\ast)(j^\ast)^{1 - \psi_1} \exp(\psi_1(r - k))/(\delta(1-\kappa)\psi_0\psi_1)
$$

gives the formula for $\rho$. Setting the third to zero and dividing by $\exp(r)$ gives

$$
\delta\kappa/(e^\ast \exp(r)) = V_r/\exp(r) - V_f + (1-\kappa)\big(\Gamma'(\beta f)\beta + \zeta_D(z)\cdot(1,0)\big),
$$

and multiplying by $(\alpha - i^\ast - j^\ast)/(\delta(1-\kappa))$ gives the formula for $\mathrm{scc}$.

The theorem is a set of identities at an action satisfying the first-order conditions; it does not assert that $V$ solves the HJB equation, that $V_d = \kappa - 1$ is derived, or that $a^\ast$ maximizes the HJB maximand. The source calls the two terms

$$
-V_f + (1-\kappa)\big(\Gamma'(\beta f)\beta + \zeta_D(z)\cdot(1,0)\big)
$$

the externality part of the social cost of carbon.

## Depends on

- [Stochastic climate–economy model with reserves and damages](stochastic-climate-economy-with-reserves-and-damages.md)

## Proof depends on

None.

## Sources

- M. Barnett, W. Brock and L. P. Hansen, "Pricing uncertainty induced by climate change", *Review of Financial Studies* 33(3):1024–1066, 2020, <https://doi.org/10.1093/rfs/hhz144>; authors' final main text (author website file dated January 30, 2020): Section 2.2 (state evolution), equation (2) (damage dynamics), Section 3.1 (HJB equation (4), the coefficient $\kappa - 1$, the pertinent terms and first-order conditions (5)–(7)), Section 3.1.1 (relative prices, equation (8)) and Section 3.1.2 (social cost of carbon and equation (9)), read from page images (pp. 17–19).
