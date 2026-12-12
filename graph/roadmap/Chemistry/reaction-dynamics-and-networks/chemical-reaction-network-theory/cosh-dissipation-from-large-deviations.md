# Mielke–Patterson–Peletier–Renger Cosh Gradient Structure from Large Deviations

The large-deviation rate functional of the stochastic particle model of a mass-action network determines, under detailed balance, a generalized gradient structure for the reaction-rate equation with a cosh-type dissipation potential and a sinh flux-force relation.

Consider $R$ reversible reaction pairs $\alpha^{r}\rightleftharpoons\beta^{r}$ on $n$ species with forward and backward rate constants $k^{r}_{+},k^{r}_{-}>0$, stoichiometric matrix $\Gamma$ with columns $\gamma^{r}=\beta^{r}-\alpha^{r}$, and reaction-rate equation $\dot c=\Gamma J(c)$ with $J_r(c)=k^{r}_{+}c^{\alpha^{r}}-k^{r}_{-}c^{\beta^{r}}$. In the stochastic model with volume $V$, concentrations $c^{V}(t)$ are molecule counts divided by $V$, reactions fire with the classically scaled mass-action propensities, and $W^{V}_r(t)$ is $1/V$ times the number of forward minus backward firings of pair $r$ up to time $t$, so that $c^{V}(t)=c^{V}(0)+\Gamma W^{V}(t)$. For $c\in\mathbb{R}^n_{>0}$, $j,\zeta\in\mathbb{R}^R$ set

$$
H(c,\zeta)=\sum_{r=1}^{R}\Bigl(k^{r}_{+}c^{\alpha^{r}}\bigl(e^{\zeta_r}-1\bigr)+k^{r}_{-}c^{\beta^{r}}\bigl(e^{-\zeta_r}-1\bigr)\Bigr),\qquad\mathcal{L}(c,j)=\sup_{\zeta\in\mathbb{R}^R}\bigl(\langle j,\zeta\rangle-H(c,\zeta)\bigr).
$$

**Theorem.** (i) As $V\to\infty$, with converging initial data, the large-deviation rate functional of $(c^{V},W^{V})$ on $[0,T]$ computed in the source is $I(c,w)=\int_0^T\mathcal{L}(c(t),\dot w(t))\,dt$ for absolutely continuous $w$ with $c(t)=c(0)+\Gamma w(t)$, and $+\infty$ otherwise.

(ii) Assume detailed balance: there is $c^{*}\in\mathbb{R}^n_{>0}$ with $k^{r}_{+}(c^{*})^{\alpha^{r}}=k^{r}_{-}(c^{*})^{\beta^{r}}$ for every $r$. Let $E(c)=\sum_i\bigl(c_i\ln(c_i/c^{*}_i)-c_i+c^{*}_i\bigr)$, $F(c)=-\Gamma^{T}\nabla E(c)$, $\sigma_r(c)=\sqrt{k^{r}_{+}k^{r}_{-}c^{\alpha^{r}}c^{\beta^{r}}}$, and

$$
\Psi^{*}(c,\zeta)=\sum_{r=1}^{R}4\sigma_r(c)\Bigl(\cosh\frac{\zeta_r}{2}-1\Bigr),\qquad\Psi(c,j)=\sup_{\zeta\in\mathbb{R}^R}\bigl(\langle j,\zeta\rangle-\Psi^{*}(c,\zeta)\bigr).
$$

Then for all $c\in\mathbb{R}^n_{>0}$ and $j\in\mathbb{R}^R$

$$
\mathcal{L}(c,j)=\frac{1}{2}\Bigl(\Psi(c,j)+\Psi^{*}(c,F(c))-\langle j,F(c)\rangle\Bigr),\qquad J_r(c)=2\sigma_r(c)\sinh\frac{F_r(c)}{2}=\partial_{\zeta_r}\Psi^{*}(c,F(c)).
$$

Hence along positive paths with $\dot c=\Gamma\dot w$ one has $I=\frac{1}{2}\int_0^T\bigl(\Psi(c,\dot w)+\Psi^{*}(c,F(c))\bigr)dt+\frac{1}{2}\bigl(E(c(T))-E(c(0))\bigr)\ge 0$, with equality exactly for solutions of the reaction-rate equation, which is therefore the generalized gradient flow $\dot c=\Gamma\,\partial_\zeta\Psi^{*}(c,-\Gamma^{T}\nabla E(c))$.

## Context

The theorem derives the thermodynamic structure of chemical kinetics, free energy plus a non-quadratic dissipation, from the fluctuations of the underlying particle system, singling out the cosh dissipation and the sinh flux-force law over the quadratic gradient structure.

## Depends on

None.

## Proof depends on

None.

## Expansion

Part (i) contracts the large-deviation principle of the independent forward and backward Poisson clocks onto net fluxes; the Lagrangian of a Poisson process with intensity $\lambda$ is $j\ln(j/\lambda)-j+\lambda$, and the contraction to a net flux equals the Legendre transform of $H$. For (ii) write $k^{r}_{+}c^{\alpha^{r}}=\sigma_re^{F_r/2}$ and $k^{r}_{-}c^{\beta^{r}}=\sigma_re^{-F_r/2}$, which is exactly detailed balance; then $H(c,\zeta)=\sum_r2\sigma_r\bigl(\cosh(\zeta_r+F_r/2)-\cosh(F_r/2)\bigr)$, and the substitution $\eta=\zeta+F/2$ gives the displayed decomposition, using the Legendre duality between $\Psi$ and $\Psi^{*}$ and $\langle j,F\rangle=-\frac{d}{dt}E(c)$ when $\dot c=\Gamma j$. Needed sub-lemmas: path large deviations for density-dependent jump processes with rates vanishing on the boundary, contraction principle, Legendre transforms of cosh-type functions, and the energy-dissipation balance characterization of gradient flows.

## Sources

- A. Mielke, R. I. A. Patterson, M. A. Peletier and D. R. M. Renger, Non-equilibrium thermodynamical principles for chemical reactions with mass-action kinetics, SIAM J. Appl. Math. 77 (2017) 1562–1585, [doi:10.1137/16M1102240](https://doi.org/10.1137/16M1102240)
