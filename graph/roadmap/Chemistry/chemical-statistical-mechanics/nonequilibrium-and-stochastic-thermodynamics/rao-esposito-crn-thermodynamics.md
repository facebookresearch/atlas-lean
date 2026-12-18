# Rao–Esposito Second Law for Open Chemical Reaction Networks

For open mass-action reaction networks with ideal dilute species and chemostats, the entropy production rate splits exactly into minus the rate of change of a semigrand Gibbs free energy, a driving work and a nonconservative work; without driving and emergent cycles that free energy is a Lyapunov function.

Let the species set be $\Sigma=X\cup Y$ (internal $X$, chemostatted $Y$), reactions $\rho=1,\dots,r$ with stoichiometric vectors $\nu_{\pm\rho}\in\mathbb{Z}_{\ge0}^{\Sigma}$ and net stoichiometric matrix $S$ with columns $S_{\rho}=\nu_{-\rho}-\nu_{+\rho}$, concentrations $z\in(0,\infty)^{\Sigma}$, rate constants $k_{\pm\rho}>0$, and mass-action fluxes $J_{\pm\rho}=k_{\pm\rho}z^{\nu_{\pm\rho}}$, $J_{\rho}=J_{+\rho}-J_{-\rho}$. Internal species obey $\dot z_{x}=\sum_{\rho}S_{x\rho}J_{\rho}$; chemostat concentrations $z_{y}(t)>0$ are prescribed $C^{1}$ functions, with exchange currents $I_{y}=\dot z_{y}-\sum_{\rho}S_{y\rho}J_{\rho}$. With $RT>0$ and standard potentials $\mu^{\circ}_{\sigma}$, set $\mu_{\sigma}=\mu^{\circ}_{\sigma}+RT\ln z_{\sigma}$ and assume local detailed balance $RT\ln(k_{+\rho}/k_{-\rho})=-\sum_{\sigma}S_{\sigma\rho}\mu^{\circ}_{\sigma}$. Define

$$
T\dot\Sigma=RT\sum_{\rho}J_{\rho}\ln\frac{J_{+\rho}}{J_{-\rho}}\ \ge0,\qquad G=\sum_{\sigma\in\Sigma}\big(z_{\sigma}\mu_{\sigma}-RTz_{\sigma}\big).
$$

Let $\ell^{1},\dots,\ell^{B}\in\ker S^{\mathsf T}$ be conservation laws whose restrictions to $Y$ form a basis of $\{\ell|_{Y}:\ell\in\ker S^{\mathsf T}\}$ (broken laws), choose $Y_{p}\subseteq Y$ with $|Y_{p}|=B$ and $(\ell^{b}_{y})_{b,\,y\in Y_{p}}$ invertible, put $Y_{f}=Y\setminus Y_{p}$, define $\mu_{b}(t)$ by $\mu_{y}=\sum_{b}\mu_{b}\ell^{b}_{y}$ for $y\in Y_{p}$, forces $\mathcal{F}_{y}=\mu_{y}-\sum_{b}\mu_{b}\ell^{b}_{y}$ for $y\in Y_{f}$, moieties $L_{b}=\ell^{b}\cdot z$, and

$$
\mathcal{G}=G-\sum_{b}\mu_{b}L_{b},\qquad \dot W_{\mathrm{driv}}=-\sum_{b}\dot\mu_{b}L_{b},\qquad \dot W_{\mathrm{nc}}=\sum_{y\in Y_{f}}\mathcal{F}_{y}I_{y}.
$$

Then along every solution

$$
T\dot\Sigma=-\frac{d\mathcal{G}}{dt}+\dot W_{\mathrm{driv}}+\dot W_{\mathrm{nc}}\ \ge0 .
$$

If the chemostats are constant and $Y_{f}=\emptyset$ (no emergent cycles), then $d\mathcal{G}/dt=-T\dot\Sigma\le0$, with equality iff $J_{+\rho}=J_{-\rho}$ for all $\rho$. If moreover $z^{\mathrm{eq}}$ is an equilibrium with the same chemostat values and the same unbroken moieties as $z$, then $\mathcal{G}(z)-\mathcal{G}(z^{\mathrm{eq}})=RT\sum_{\sigma}\big[z_{\sigma}\ln(z_{\sigma}/z^{\mathrm{eq}}_{\sigma})-z_{\sigma}+z^{\mathrm{eq}}_{\sigma}\big]\ge0$.

## Context

This decomposition gives the thermodynamics of open chemical networks the same structure as stochastic thermodynamics, identifying the nonequilibrium free energy and the work done by chemostats that sustains metabolic and synthetic reaction cycles.

## Depends on

None.

## Proof depends on

None.

## Expansion

Mass action and local detailed balance give $RT\ln(J_{+\rho}/J_{-\rho})=-\sum_{\sigma}S_{\sigma\rho}\mu_{\sigma}$, so $T\dot\Sigma=-\sum_{\sigma}\mu_{\sigma}(S J)_{\sigma}$, while $\partial G/\partial z_{\sigma}=\mu_{\sigma}$ gives $dG/dt=\sum_{\sigma}\mu_{\sigma}\dot z_{\sigma}=-T\dot\Sigma+\sum_{y}\mu_{y}I_{y}$. Since $\ell^{b}S=0$, $dL_{b}/dt=\sum_{y}\ell^{b}_{y}I_{y}$; inserting $\mu_{y}=\sum_{b}\mu_{b}\ell^{b}_{y}+\mathcal{F}_{y}$ (with $\mathcal{F}_{y}=0$ on $Y_{p}$) and the product rule yields the decomposition. The Lyapunov statement uses that equilibrium potentials lie in the span of conservation laws, so the linear terms cancel against conserved unbroken moieties. Key sub-lemmas: the logarithmic identity for mass-action fluxes, existence of the basis and of $Y_{p}$ by a rank argument, and the identification of $|Y_{f}|$ with the number of emergent cycles (Polettini-Esposito).

## Sources

- [R. Rao and M. Esposito, Nonequilibrium Thermodynamics of Chemical Reaction Networks: Wisdom from Stochastic Thermodynamics, Phys. Rev. X 6 (2016), 041064](https://doi.org/10.1103/PhysRevX.6.041064)
- [M. Polettini and M. Esposito, Irreversible thermodynamics of open chemical networks. I. Emergent cycles and broken conservation laws, J. Chem. Phys. 141 (2014), 024117](https://doi.org/10.1063/1.4886396)
