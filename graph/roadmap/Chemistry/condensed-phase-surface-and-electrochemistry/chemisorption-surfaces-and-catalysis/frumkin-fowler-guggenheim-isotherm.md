# Frumkin–Fowler–Guggenheim Isotherm and 2D Condensation Threshold

The mean-field lattice-gas isotherm $Kp=\frac{\theta}{1-\theta}e^{-zw\theta/k_BT}$ is strictly increasing in coverage exactly when $zw/k_BT\le4$; beyond that it has a van der Waals loop and 2D condensation, with critical point $\theta_c=1/2$, $k_BT_c=zw/4$.

Consider localized adsorption on a lattice of coordination number $z\ge1$ with nearest-neighbour pair energy $-w$ ($w>0$ attractive) treated in the Bragg–Williams mean-field approximation, in equilibrium with an ideal gas at pressure $p>0$. With $K>0$ the coverage-independent Langmuir constant, the isotherm is the relation between $p$ and the coverage $\theta\in(0,1)$ given by

$$
Kp(\theta)=\frac{\theta}{1-\theta}\exp\Big(-\frac{zw\,\theta}{k_BT}\Big),\qquad u:=\frac{zw}{k_BT}>0.
$$

**(i) Monotonicity.** $p(\theta)$ is strictly increasing on $(0,1)$ if and only if $u\le4$.

**(ii) Loop.** If $u>4$, then $p'(\theta)<0$ exactly on $(\theta_-,\theta_+)$ with $\theta_\pm=\frac12\big(1\pm\sqrt{1-4/u}\big)$.

**(iii) Critical point.** The threshold $u=4$ gives the critical coverage $\theta_c=1/2$ and critical temperature $k_BT_c=zw/4$.

**(iv) Coexistence.** The function $\ln(Kp)+u/2=\ln\frac{\theta}{1-\theta}-u(\theta-\tfrac12)$ is odd about $\theta=\tfrac12$. Hence for $u>4$ the equal-area (Maxwell) construction in the $(\theta,\ln p)$ plane gives coexistence at $\ln(Kp_{\mathrm{coex}})=-u/2$ between the coverages $\theta_1$ and $1-\theta_1$, where $\theta_1\in(0,\tfrac12)$ is the unique root of $\ln\frac{\theta}{1-\theta}=u(\theta-\tfrac12)$ in that interval.

## Context

Lateral interactions turn the Langmuir isotherm into the Frumkin (electrochemical) or Fowler–Guggenheim (gas-phase) isotherm, the simplest model of adsorbate islanding and two-dimensional condensation on surfaces. Its critical temperature $zw/4$ is the mean-field value for the lattice gas.

## Depends on

None.

## Proof depends on

None.

## Expansion

Differentiating, $\frac{d}{d\theta}\ln p=\frac{1}{\theta(1-\theta)}-u$, and $1/(\theta(1-\theta))$ has minimum $4$ on $(0,1)$, attained only at $\theta=\tfrac12$; for $u=4$ the derivative vanishes only at one point, so $p$ is still strictly increasing, which gives (i)–(iii). For (iv), coexisting phases have equal chemical potential $\mu=k_BT\ln p+\mathrm{const}$ and equal spreading pressure, and the Gibbs relation $d\Phi\propto\theta\,d\mu$ turns equal spreading pressure into equal areas in the $(\theta,\mu)$ plane; oddness about $(\tfrac12,-u/2)$ places the tie line there by symmetry. Uniqueness of $\theta_1$ uses strict convexity of $\ln\frac{\theta}{1-\theta}$ on $(0,\tfrac12]$. The prerequisites are the Bragg–Williams free energy of the lattice gas and its chemical potential, elementary calculus, and the thermodynamics of phase coexistence for the adsorbed layer.

## Sources

- [G. Barbero, L. R. Evangelista and I. Lelidis, Effective adsorption energy and generalization of the Frumkin–Fowler–Guggenheim isotherm, J. Mol. Liq. 320 (2020), 114795.](https://doi.org/10.1016/j.molliq.2020.114795)
- [R. H. Fowler and E. A. Guggenheim, Statistical Thermodynamics, Cambridge University Press (1939), Ch. X (Adsorption).](https://doi.org/10.1017/CBO9780511693106)
