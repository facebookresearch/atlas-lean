# Landau-Zener Nonadiabatic Transition Theorem

For a two-state system swept linearly through an avoided crossing, the probability of staying on the initial diabatic state is exactly $\exp(-2\pi V^2/(\hbar\alpha))$, and the same formula is the rigorous leading-order transition probability at generic small-gap avoided crossings.

**Exact model.** Let $\hbar>0$, $\alpha>0$ and $V\in\mathbb{R}$. For $t\in\mathbb{R}$ let

$$
H(t)=\begin{pmatrix}\alpha t/2 & V\\ V & -\alpha t/2\end{pmatrix},
$$

and let $c(t)=(c_1(t),c_2(t))^{T}\in\mathbb{C}^2$ solve $i\hbar\,\dot c(t)=H(t)c(t)$. For every solution the limits $|c_j(\pm\infty)|:=\lim_{t\to\pm\infty}|c_j(t)|$ exist for $j=1,2$ (the phases diverge only logarithmically). If $|c_1(-\infty)|=1$ (so $|c_2(-\infty)|=0$), then

$$
|c_1(+\infty)|^2=\exp\!\left(-\frac{2\pi V^2}{\hbar\alpha}\right),\qquad |c_2(+\infty)|^2=1-\exp\!\left(-\frac{2\pi V^2}{\hbar\alpha}\right).
$$

Here $c_1$ is the amplitude of the diabatic state with energy $\alpha t/2$; the difference of the two diabatic energies has constant slope $\alpha$. For $V=0$ the probability equals $1$.

**Adiabatic-limit version.** Let $\varepsilon>0$ and $\delta\ge 0$, and let $H(t,\delta)$ be a smooth family of real symmetric $2\times2$ matrices whose eigenvalues cross only at $(t,\delta)=(0,0)$, whose eigenvalues stay separated by a positive constant for $|t|\ge t_0>0$, and which, up to a multiple of the identity and a smooth change of the diabatic basis, has the local normal form

$$
H(t,\delta)=\begin{pmatrix}\beta t & \gamma\delta\\ \gamma\delta & -\beta t\end{pmatrix}+O(t^2+\delta^2)\qquad\text{as }(t,\delta)\to(0,0),
$$

with constants $\beta>0$ and $\gamma\neq0$. Consider $i\varepsilon\,\partial_t\psi=H(t,\delta)\psi$ with $\psi$ starting in one adiabatic eigenstate as $t\to-\infty$, and let $P(\varepsilon,\delta)$ be the probability of ending in the other adiabatic eigenstate as $t\to+\infty$. If $\delta=\sqrt{\lambda\varepsilon}$ with fixed $\lambda>0$, then

$$
\lim_{\varepsilon\to0}P(\varepsilon,\sqrt{\lambda\varepsilon})=\exp\!\left(-\frac{\pi\lambda\gamma^2}{\beta}\right),
$$

which is the exact-model value with $\hbar=\varepsilon$, $\alpha=2\beta$ and $V=\gamma\delta$.

## Context

The Landau-Zener formula is the basic law of nonadiabatic transitions at avoided crossings of potential energy curves and underlies curve-crossing models of predissociation, charge transfer, electron transfer and surface-hopping algorithms.

## Depends on

None.

## Proof depends on

None.

## Expansion

In the exact model, eliminating $c_1$ gives a second-order equation for $c_2$ that becomes Weber's equation after the substitution $z=e^{i\pi/4}\sqrt{\alpha/\hbar}\,t$, so $c_2$ is a combination of parabolic-cylinder functions $D_\nu(z)$ with $\nu=-iV^2/(\hbar\alpha)$. The initial condition selects one parabolic-cylinder function, and the large-$|z|$ asymptotics of $D_\nu$ along the rays $\arg z=\pi/4$ and $\arg z=-3\pi/4$, with the connection formula involving $\Gamma(-\nu)$ and the identity $|\Gamma(iy)|^2=\pi/(y\sinh \pi y)$, yield the stated moduli. The adiabatic-limit version is Hagedorn's theorem: one proves adiabatic decoupling away from the crossing, rescales time by $\sqrt{\varepsilon}$ near $t=0$ so that the normal form converges to the exact model, and controls the matching errors uniformly. Prerequisites include parabolic-cylinder functions with their Stokes connection formulas, existence of modulus limits for linear ODEs with logarithmically divergent phases, and a quantitative adiabatic theorem with matched inner and outer regions.

## Sources

- [C. Zener, Non-adiabatic crossing of energy levels, Proc. R. Soc. Lond. A 137, 696-702 (1932)](https://doi.org/10.1098/rspa.1932.0165)
- [G. A. Hagedorn, Proof of the Landau-Zener formula in an adiabatic limit with small eigenvalue gaps, Commun. Math. Phys. 136, 433-449 (1991)](https://doi.org/10.1007/BF02099068)
