# Persistence of the invariant torus near the uncoupling limit

Consider two identical oscillators in Hopf normal form with $\mathbb Z_2$-symmetric coupling, truncated at cubic order,

$$\dot z_1=z_1(\lambda+i\omega+\alpha_{01}|z_1|^2)+\epsilon\,G(z_1,z_2),\qquad \dot z_2=z_2(\lambda+i\omega+\alpha_{01}|z_2|^2)+\epsilon\,G(z_2,z_1),$$

$z_j\in\mathbb C$, with the rotation-equivariant coupling

$$G(z_1,z_2)=z_1\bigl(\alpha_{\epsilon0}+\alpha_{\epsilon1}|z_1|^2+\alpha_{\epsilon2}|z_2|^2+\alpha_{\epsilon3}\bar z_2z_1\bigr)+z_2\bigl(\beta_{\epsilon0}+\beta_{\epsilon1}|z_1|^2+\beta_{\epsilon2}|z_2|^2+\beta_{\epsilon3}\bar z_1z_2\bigr),$$

where $\alpha_{01},\alpha_{\epsilon k},\beta_{\epsilon k}\in\mathbb C$, $\alpha_{01}=\alpha_{01R}+i\alpha_{01I}$ with $\alpha_{01R}<0$ (supercritical), $\omega\neq0$ and $\lambda>0$. Assume moreover that the uncoupled oscillations have nonzero angular speed, $\omega-\lambda\alpha_{01I}/\alpha_{01R}\neq0$.

**Uncoupled limit.** For $\epsilon=0$, with $s=|z_1|+|z_2|$, $d=|z_1|-|z_2|$ and phase difference $\Delta\varphi = \varphi_2 - \varphi_1$ (where $z_j = |z_j|e^{i\varphi_j}$),

$$\dot s=s\Bigl(\lambda+\tfrac{\alpha_{01R}}4(s^2+3d^2)\Bigr),\qquad \dot d=d\Bigl(\lambda+\tfrac{\alpha_{01R}}4(d^2+3s^2)\Bigr),\qquad \dot{\Delta\varphi}=-\alpha_{01I}\,sd .$$

The invariant sets are the origin $\mathcal S_0$ (unstable); the 2-torus $\mathcal T_0=\{|z_1|=|z_2|=\sqrt{-\lambda/\alpha_{01R}}\}$, which is filled with periodic orbits of the same period, along which each phase advances at the rate $\omega-\lambda\alpha_{01I}/\alpha_{01R}$, and has normal characteristic exponents $-2\lambda$ (double); and the two saddle periodic orbits $\mathcal S^2=\{|z_1|=\sqrt{-\lambda/\alpha_{01R}},\ z_2=0\}$ and $\mathcal S^3=\{z_1=0,\ |z_2|=\sqrt{-\lambda/\alpha_{01R}}\}$, with characteristic exponents $-2\lambda$ and $\lambda\pm i\omega$.

**Lemma (the source's Lemma 1).** For fixed $\lambda>0$ there is $\epsilon_0=\epsilon_0(\lambda)>0$ such that for $0\le\epsilon\le\epsilon_0$ the coupled system has a stable invariant 2-torus $\mathcal T_\epsilon$ that is $C^1$-close to $\mathcal T_0$.

**The saddle orbits (the source's Section 3.2.1).** For fixed $\lambda>0$ and $\epsilon$ small enough, the coupled system has periodic orbits $\mathcal S^2_\epsilon,\mathcal S^3_\epsilon$ that are $C^1$-close to $\mathcal S^2,\mathcal S^3$.

## Remarks

**The source's version.** The system is the truncated normal form (3), whose coupling is the truncation of an $N$-degree polynomial "equivariant under the rotational symmetries $F_N(z_1e^{i\phi},z_2e^{i\phi},\epsilon)=e^{i\phi}F_N(z_1,z_2,\epsilon)$", "where the constants $\alpha_{01},\alpha_{\epsilon i},\beta_{\epsilon i}\in\mathbb{C}$ with the restriction $Re(\alpha_{01})<0$ because the Hopf bifurcation is supercritical"; for the oscillators the source assumes "that the eigenvalues of $DH_\lambda(0)$ are $\lambda\pm i\omega$ with $\omega\neq0$" (Section 2). For $\epsilon=0$, the periodic orbits (20) have $\varphi_1(t)=\varphi_{10}+(\omega-\lambda\frac{\alpha_{01I}}{\alpha_{01R}})t$, and "Notice that the periodic orbits $S_1(\varphi_{20})$ fill the torus $T_0$." The orbits (23), $S_2=\{z_1=\sqrt{-\lambda/\alpha_{01R}}\,e^{i\varphi_1(t)},\ z_2=0,\ \varphi_1(t)=\varphi_{10}+(\omega-\lambda\frac{\alpha_{01I}}{\alpha_{01R}})t\}$ and likewise $S_3$, are periodic solutions "of the original system (3) for $\epsilon=0$ which have characteristic exponents $-2\lambda,\lambda\pm i\omega$. Therefore, they are hyperbolic periodic orbits of saddle type for $\lambda>0$." Then: "Solutions $S_2$ and $S_3$ are hyperbolic periodic orbits for $\lambda>0$ and $\epsilon=0$. Therefore, for $\lambda>0$ fixed and $\epsilon$ small enough, there exist periodic orbits $S^2_\epsilon$ and $S^3_\epsilon$ that are $C^1$-close to the unperturbed ones." Lemma 1: "For a fixed value of $\lambda>0$, there exists $\epsilon_0=\epsilon_0(\lambda)$ such that, for any $0\le\epsilon\le\epsilon_0$, system (3) has a stable 2-dimensional torus $T_\epsilon$ that is $C^1$-close to $T_0$." (Section 3.2.1.)

These periodic-orbit claims fail when $\omega-\lambda\alpha_{01I}/\alpha_{01R}=0$, where $S_2$, $S_3$ and the orbits filling $T_0$ are circles of equilibria; the source leaves the hypothesis of nonzero angular speed implicit, and its whole construction presupposes it: "The invariant 2-torus $T_0$ is the product of two periodic orbits with the same period in the uncoupled case $\epsilon=0$. Note that $T_0$ is normally hyperbolic as each periodic orbit is linearly stable and the torus is foliated with periodic orbits" (Section 3.2.1), and its persistence argument for $S^2_\epsilon$ and $S^3_\epsilon$ starts from "hyperbolic periodic orbits". See the expansion.

## Expansion

As in the source (Section 3.2.1): in the uncoupled system the amplitudes relax independently to the Hopf radius at rate $2\lambda$ while the phases rotate rigidly, so $\mathcal T_0$ attracts in its normal directions much faster than anything happens along it (only a rotation): it is normally hyperbolic. Fenichel's theorem then gives a nearby invariant torus for small perturbations, and the orbits $\mathcal S^{2,3}$ persist because they are hyperbolic.

The coupling selects what happens on $\mathcal T_\epsilon$: after averaging, the phase difference obeys a slow equation whose equilibria give in-phase and anti-phase locked states, while $\mathcal S^{2,3}_\epsilon$ are winner-take-all states. How these continue as $\epsilon$ grows, and how they produce the switching regimes of perceptual bistability models, is studied numerically and via the full normal form.

Derived here, not stated in the source: without nonzero angular speed the saddle-orbit statement fails. For $\lambda=1$, $\omega=1$ and $\alpha_{01}=-1-i$ the speed is $1-1\cdot(-1)/(-1)=0$, and at $\epsilon=0$ each oscillator is $\dot r=r(1-r^2)$, $\dot\varphi=1-r^2$ in polar coordinates. So $\mathcal S^2$, $\mathcal S^3$ and $\mathcal T_0$ consist of equilibria, and no nonconstant periodic orbit lies near $\mathcal S^2$: such an orbit needs $r_2=0$, since the origin of the second oscillator is a hyperbolic source, so no orbit other than the origin stays near it, and then a constant $r_1$, since $r_1$ tends to $1$ monotonically, which gives $r_1 = 1$ and $\dot\varphi_1=0$. The torus statement still holds there, since a torus of equilibria with normal rate $-2\lambda$ is normally hyperbolic.

Derived here, not stated in the source: for $\epsilon$ small the orbits $\mathcal S^2_\epsilon$, $\mathcal S^3_\epsilon$ are again hyperbolic and of saddle type, since hyperbolicity of a periodic orbit is an open condition. With nonzero angular speed, both statements also hold for any coupling $G$ given by linear and cubic polynomials in $z_1,z_2,\bar z_1,\bar z_2$, not only the rotation-equivariant polynomial above: on a compact neighbourhood $\epsilon G$ is a $C^1$-small perturbation, so Fenichel's theorem gives the torus and the persistence of hyperbolic periodic orbits gives the saddle orbits.

## Sources

- A. Pérez-Cervera, P. Ashwin, G. Huguet, T. M. Seara, J. Rankin, "The uncoupling limit of identical Hopf bifurcations with an application to perceptual bistability", Journal of Mathematical Neuroscience 9 (2019) 7, <https://doi.org/10.1186/s13408-019-0075-2>, PMCID PMC6682846. Section 2, Eqs. (1)–(3); Section 3.2.1, Eqs. (14)–(23) and Lemma 1.
