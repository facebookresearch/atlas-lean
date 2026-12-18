# Gerischer Overlap-Integral Rate Law at Semiconductor Electrodes

In Gerischer's model the electron-transfer rate between a semiconductor band and a redox couple is an energy integral over band states, occupancy and Gaussian redox level distributions; with band edges pinned, the conduction-band cathodic current changes by one decade per 2.303 thermal volts of potential.

Let $k_BT>0$, reorganization energy $\lambda>0$, and redox Fermi level $E_{redox}$. The fluctuating-level densities of the oxidized (acceptor) and reduced (donor) species are

$$
W_{ox}(E)=\frac{1}{\sqrt{4\pi\lambda k_BT}}\exp\!\left[-\frac{(E-E_{redox}-\lambda)^2}{4\lambda k_BT}\right],\qquad W_{red}(E)=\frac{1}{\sqrt{4\pi\lambda k_BT}}\exp\!\left[-\frac{(E-E_{redox}+\lambda)^2}{4\lambda k_BT}\right].
$$

Let the conduction band occupy energies $E\ge E_{c,s}$ at the surface, with density of states $g_c(E)\ge0$, electron occupancy $f(E)=1/(1+e^{(E-E_F)/k_BT})$, Fermi level $E_F=-eU+\text{const}$ for electrode potential $U$, and a tunneling factor $\nu(E)\ge0$, with $\int_{E_{c,s}}^\infty\nu g_cW_{ox}\,dE<\infty$ and $\int_{E_{c,s}}^\infty\nu g_cW_{ox}e^{-E/k_BT}\,dE>0$. The cathodic conduction-band current density for oxidant concentration $c_{ox}$ is

$$
j_c(U)=e\,c_{ox}\int_{E_{c,s}}^{\infty}\nu(E)\,g_c(E)\,f(E)\,W_{ox}(E)\,dE,
$$

and the anodic injection current is $j_a(U)=e\,c_{red}\int_{E_{c,s}}^\infty\nu g_c(1-f)W_{red}\,dE$. Assume band-edge pinning ($E_{c,s}$, $g_c$, $\nu$, $W_{ox}$, $W_{red}$ independent of $U$) and replace $f$ by its nondegenerate limit $e^{-(E-E_F)/k_BT}$ (valid when $E_{c,s}-E_F\gg k_BT$). Then

$$
j_c(U)=K\,e^{-eU/k_BT},\qquad \frac{d\ln j_c}{dU}=-\frac{e}{k_BT},
$$

with $K>0$ independent of $U$, so $|dU/d\log_{10}j_c|=(\ln10)k_BT/e$ (about 59 mV at 25 °C), corresponding to an apparent transfer coefficient of exactly one; and with $1-f$ replaced by $1$ (empty band), $j_a$ is independent of $U$.

## Context

Gerischer's model is the basic framework for charge transfer at semiconductor–electrolyte interfaces, explaining why majority-carrier currents follow a 59 mV per decade law and why photoelectrochemical currents are controlled by surface carrier densities rather than by Butler–Volmer kinetics.

## Depends on

None.

## Proof depends on

None.

## Expansion

Under the nondegenerate approximation, $f(E)=e^{E_F/k_BT}e^{-E/k_BT}$, so $j_c=e\,c_{ox}e^{E_F/k_BT}\int_{E_{c,s}}^\infty\nu g_cW_{ox}e^{-E/k_BT}dE$; by pinning the integral is a positive constant independent of $U$, and $E_F=-eU+\text{const}$ gives the exponential law with slope $-e/k_BT$. With $1-f\equiv1$ the injection integral has no $U$-dependence. The Gaussian form of $W_{ox}$ and $W_{red}$ follows from the classical harmonic (Marcus) model of solvent fluctuations, which is a modeling prerequisite. Key sub-lemmas: dominated convergence to justify the nondegenerate limit with explicit error $O(e^{-(E_{c,s}-E_F)/k_BT})$ relative to the leading term, and the electrostatic argument that pinning holds when the Helmholtz-layer drop is independent of $U$ (no surface states, depletion regime).

## Sources

- [H. Gerischer, Über den Ablauf von Redoxreaktionen an Metallen und an Halbleitern, Z. Phys. Chem. N.F. 26 (1960) 223–247](https://doi.org/10.1524/zpch.1960.26.3_4.223)
