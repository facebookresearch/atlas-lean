# Mielke's Riemannian gradient-flow structure theorem for detailed-balanced reaction–diffusion systems

A reaction–diffusion system with mass-action kinetics satisfying detailed balance is the gradient flow of the relative Boltzmann entropy for an Onsager operator that adds a Wasserstein-type diffusion part and a log-mean weighted reaction part; entropy decreases along solutions.

Let $\Omega\subset\mathbb{R}^d$ be a bounded domain with smooth boundary and outer normal $\nu$, and let $X_1,\dots,X_m$ react by $R$ reversible mass-action reactions $\sum_i\alpha^r_iX_i\rightleftharpoons\sum_i\beta^r_iX_i$, $\alpha^r,\beta^r\in\mathbb{Z}^m_{\ge0}$, $\alpha^r\ne\beta^r$, with forward and backward rate constants $k^r_\pm>0$. Assume *detailed balance*: there is $c^*\in(0,\infty)^m$ with $k^r_+(c^*)^{\alpha^r}=k^r_-(c^*)^{\beta^r}=:\kappa_r$ for every $r$. With diffusion coefficients $\delta_1,\dots,\delta_m>0$ the system is

$$\partial_tc_i=\delta_i\Delta c_i-\sum_{r=1}^R\kappa_r\Bigl(\frac{c^{\alpha^r}}{(c^*)^{\alpha^r}}-\frac{c^{\beta^r}}{(c^*)^{\beta^r}}\Bigr)(\alpha^r_i-\beta^r_i)\ \text{ in }\Omega,\qquad\nu\cdot\nabla c_i=0\ \text{ on }\partial\Omega .$$

Let $\lambda_B(z)=z\ln z-z+1$ and $\Lambda(a,b)=(a-b)/(\ln a-\ln b)$ for $a\ne b$, $\Lambda(a,a)=a$ (the logarithmic mean), and define, for $c$ with values in $(0,\infty)^m$,

$$E(c)=\int_\Omega\sum_{i=1}^mc^*_i\,\lambda_B\Bigl(\frac{c_i}{c^*_i}\Bigr)dx,\qquad\mathbb{K}(c)\xi=-\operatorname{div}\bigl(M(c)\nabla\xi\bigr)+H(c)\xi,$$

with $M(c)=\operatorname{diag}(\delta_1c_1,\dots,\delta_mc_m)$, $\mathbb{K}(c)$ taken with the no-flux condition $\nu\cdot M(c)\nabla\xi=0$, and

$$H(c)=\sum_{r=1}^R\kappa_r\,\Lambda\Bigl(\frac{c^{\alpha^r}}{(c^*)^{\alpha^r}},\frac{c^{\beta^r}}{(c^*)^{\beta^r}}\Bigr)(\alpha^r-\beta^r)\otimes(\alpha^r-\beta^r).$$

*Theorem.* For $c$ smooth with values in $(0,\infty)^m$, $\mathbb{K}(c)$ is symmetric and positive semidefinite on $L^2(\Omega)^m$, and the system is exactly $\partial_tc=-\mathbb{K}(c)\,DE(c)$ with $DE(c)=(\ln(c_i/c^*_i))_{i}$. Consequently every classical positive solution satisfies

$$\frac{d}{dt}E(c)=-\int_\Omega\sum_i\delta_ic_i\,|\nabla\ln c_i|^2\,dx-\int_\Omega\sum_r\kappa_r(a_r-b_r)\ln\frac{a_r}{b_r}\,dx\le0,$$

with $a_r=c^{\alpha^r}/(c^*)^{\alpha^r}$ and $b_r=c^{\beta^r}/(c^*)^{\beta^r}$; the dissipation vanishes iff $c$ is spatially constant and every reaction is in equilibrium.

## Context

Research-level analysis of reaction–diffusion equations. The gradient structure unifies Otto's Wasserstein picture of diffusion with a reaction metric, and is the basis for entropy methods, evolutionary $\Gamma$-convergence and geodesic convexity questions. Without detailed balance (for example complex balance only) this symmetric structure is generally unavailable.

## Depends on

- [Is Detailed Balanced](../../../../Biology/systems-biology/reaction-network-structure/weakly-reversible-deficiency-zero-realizations/complex-detailed-balance/is-detailed-balanced.md)

## Proof depends on

None.

## Expansion

With $\xi=DE(c)$ one has $(\alpha^r-\beta^r)\cdot\xi=\ln a_r-\ln b_r$, so $H(c)\xi=\sum_r\kappa_r(a_r-b_r)(\alpha^r-\beta^r)$, which is minus the reaction term; and $M(c)\nabla\xi=(\delta_i\nabla c_i)_i$, so the diffusion part and the boundary condition match. Symmetry and positivity: $\langle\eta,\mathbb{K}\xi\rangle=\int\nabla\eta:M\nabla\xi+\int\eta\cdot H\xi$ after integrating by parts with the no-flux condition, and $\Lambda>0$. The entropy identity is the chain rule $\frac{d}{dt}E=\langle DE,\partial_tc\rangle$. A good expansion adds planned pages for the logarithmic mean and its positivity, Onsager operators on $L^2(\Omega)^m$ with Neumann conditions, and the chain rule for the relative entropy along classical solutions.

## Sources

- A. Mielke, *A gradient structure for reaction–diffusion systems and for energy-drift-diffusion systems*, Nonlinearity 24 (2011), no. 4, 1329–1346, doi:10.1088/0951-7715/24/4/016.
