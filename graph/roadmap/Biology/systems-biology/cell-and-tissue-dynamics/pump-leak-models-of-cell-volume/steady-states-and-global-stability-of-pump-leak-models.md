# Steady states and global stability of pump-leak models of cell volume

**Model.** A cell of volume $v$ contains $N$ ion species with concentrations $c_k$ and valences $z_k$, and an amount $A>0$ of impermeant organic solute of valence $z$; as in the source (Section 2), $z_k\ne0$ for at least one ionic species $k$. It is bathed in a fixed extracellular medium with concentrations $c_k^{\rm e}>0$ satisfying $\sum_kz_kc_k^{\rm e}=0$. With membrane potential $\phi$ and chemical potential jumps $\mu_k=\ln(c_k/c_k^{\rm e})+z_k\phi$, the (dimensionless) **pump-leak model** is the differential-algebraic system

$$\frac{d}{dt}(vc_k)=-j_k-p_k,\qquad \sum_kz_kc_k+\frac{zA}{v}=0,\qquad \frac{dv}{dt}=-j_{\rm w}(\pi_{\rm w}),\quad \pi_{\rm w}=\sum_kc_k^{\rm e}-\Big(\sum_kc_k+\frac Av\Big),$$

with passive fluxes $j_k$, active (pump) fluxes $p_k$ and osmotic water flux $j_{\rm w}$.

**Free energy identity.** Solutions satisfy

$$\frac{dG}{dt}=-\sum_k\mu_k(j_k+p_k)-\pi_{\rm w}j_{\rm w},\qquad G=v\Big[\sum_k\Big(c_k\big(\ln\tfrac{c_k}{c_k^{\rm e}}-1\big)+c_k^{\rm e}\Big)+\frac Av\Big(\ln\frac Av-1\Big)\Big].$$

**Theorem (linear fluxes).** Let $j=L\mu$ with $L$ symmetric positive definite, $j_{\rm w}=\zeta\pi_{\rm w}$ with $\zeta>0$, and constant pump vector $p$. Put $q=L^{-1}p$, and let $f(\phi)=\sum_kc_k^{\rm e}\big(e^{-q_k-z_k\phi}-1\big)$, which has a unique minimizer $\phi_{\min}$.

1. If $f_{\min}=f(\phi_{\min})<0$, there is exactly one steady state. It is globally asymptotically stable, the approach is exponential, and the linearization is diagonalizable with real negative eigenvalues.
2. If $f_{\min}>0$, there is no steady state and $v(t)\to\infty$ for every solution: the cell swells without bound.
3. If $f_{\min}=0$, then $v(t)\to\infty$ and $c_k(t)\to c_k^{\rm e}e^{-q_k-z_k\phi_{\min}}$.

For the same cell with $A>0$ and at least one nonzero ionic valence, the dichotomy also holds in the two-membrane epithelial model. There the cell exchanges ions and water with a mucosal and a serosal bath with fixed concentrations $c_k^{\rm m},c_k^{\rm s}>0$ (with $\sum_kz_kc_k^{\rm m}=\sum_kz_kc_k^{\rm s}=0$) and fixed potentials $\phi^{\rm m}$, $\phi^{\rm s}$, through membranes with symmetric positive semi-definite matrices $L_{\rm m}$, $L_{\rm s}$, hydraulic permeabilities $\zeta_{\rm m},\zeta_{\rm s}\ge0$ and constant pump vectors $p^{\rm m}$, $p^{\rm s}$. Each membrane follows the linear law, with its chemical potential jumps $\mu_k^{\rm m,s}=\ln(c_k/c_k^{\rm m,s})+z_k(\phi-\phi^{\rm m,s})$ measured against its own bath, and the two membrane fluxes add. If $L=L_{\rm m}+L_{\rm s}$ is positive definite and $\zeta=\zeta_{\rm m}+\zeta_{\rm s}>0$, the three cases above hold with the effective extracellular concentrations $c_k^{\rm e}=(\zeta_{\rm m}c_k^{\rm m}+\zeta_{\rm s}c_k^{\rm s})/\zeta$ and the effective pump $p=p^{\rm m}+p^{\rm s}-L_{\rm m}\beta^{\rm m}-L_{\rm s}\beta^{\rm s}$, where $\beta_k^{\rm m,s}=\ln(c_k^{\rm m,s}/c_k^{\rm e})+z_k\phi^{\rm m,s}$, so that $q=L^{-1}p$.

**Theorem (general fluxes, weak pumps).** Let the passive fluxes $j$, the pump $p$ and the water flux $j_{\rm w}$ be $C^1$ functions of their arguments, where the pump $p=p(\phi,\mu)$ may depend on $\phi$ and $\mu$. Suppose that for every $\phi$, $j_k(\phi,0)=0$ for every $k$ and $\partial j/\partial\mu(\phi,0)$ is symmetric positive definite, and that $j_{\rm w}(0)=0$ and $j_{\rm w}'(0)>0$. Let the pump flux be $\alpha p(\phi,\mu)$ with a pump strength $\alpha>0$. If $\big\langle c^{\rm e},(\partial j/\partial\mu)^{-1}p\big\rangle>0$ at $\phi=0$, $\mu=0$, then for all sufficiently small $\alpha>0$ there is a steady state with $v>0$, and it is exponentially asymptotically stable.

## Remarks

In Mori's arXiv v2, Eq. (3.94) uses $L_{\rm m}$ in the serosal correction; the formula above uses $L_{\rm s}$.

## Expansion

Without pumps, $G$ is a Lyapunov function and the cell relaxes to Donnan equilibrium only if the impermeant solute can be balanced osmotically, which generically fails: passive cells swell. Pumps supply the free energy that holds the volume finite. With linear fluxes, the shifted functional $\tilde G$ (with $\mu$ replaced by $\mu+q$) is convex in $(vc,v)$ and satisfies $d\tilde G/dt=-\langle\mu+q,L(\mu+q)\rangle-\zeta\pi_{\rm w}^2\le0$. A second Lyapunov function $J$ (the dissipation itself) blows up at the boundary of the positive orthant and rules out escape to zero concentrations. The sign of $f_{\min}$ decides whether electroneutrality and osmotic balance can hold simultaneously: $\pi_{\rm w}=0$ at the candidate steady state reduces to $f(\phi)=-A/v<0$. Pumping must therefore be strong enough, and in the right direction relative to the leaks, to keep $f_{\min}<0$; this is the mathematical form of the pump-leak hypothesis of Tosteson and Hoffman.

## Sources

- Yoichiro Mori, "Mathematical Properties of Pump-Leak Models of Cell Volume Control and Electrolyte Balance", arXiv:1104.4097v2 (2011), Section 2 (model, Proposition 2.1), Proposition 3.1, Lemmas 3.2–3.3, Proposition 3.4, Theorems 3.5, 3.7–3.8 (Section 3.3 for the epithelial model), the opening of Section 4 (the pump $\alpha p(\phi,\mu)$ and the $C^1$ assumption), Proposition 4.4 and Theorem 4.8, <https://arxiv.org/abs/1104.4097v2>. This is version 2 of the author's preprint of the article published in the Journal of Mathematical Biology (2012); the locators refer to the preprint.
