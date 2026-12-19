# Nicholson–Shain Irreversible Cyclic-Voltammetry Peak Theorem

For a totally irreversible one-electron transfer under a linear sweep and semi-infinite diffusion, the current is a universal shifted profile whose maximum fixes the peak current, the peak potential shifts by a fixed amount per decade of scan rate, and the peak width depends only on the transfer coefficient.

Consider $\mathrm{O}+e^-\to\mathrm{R}$ at a planar electrode of area $A>0$, bulk concentration $c^*>0$ of O, diffusion coefficient $D>0$, potential $E(t)=E_i-vt$ ($v>0$), temperature $T$, and totally irreversible kinetics with forward rate constant $k_f(E)=k^0\exp[-\alpha F(E-E^{0\prime})/(RT)]$, $k^0>0$, $\alpha\in(0,1)$, so the surface condition is $i/(FA)=k_f(E(t))\,c_O(0,t)$. Set $b=\alpha Fv/(RT)$ and $u=\ln\!\big(\sqrt{\pi Db}/k_f(E_i)\big)$. Writing $i(t)=FAc^*\sqrt{\pi Db}\,\chi(bt)$, semi-infinite diffusion gives the Volterra–Abel equation

$$
\chi(s)\,e^{u-s}=1-\int_0^s\frac{\chi(z)}{\sqrt{s-z}}\,dz,\qquad s\ge0,
$$

which has a unique continuous solution. As $k_f(E_i)\to0$, $\chi(s)-Y(s-u)\to0$ uniformly in $s\ge0$ for a universal function $Y$ on $\mathbb{R}$, and $\sqrt\pi\,Y$ attains its maximum $\approx0.4958$ at a single point $s_p-u\approx0.780-\ln\sqrt\pi\approx0.208$. Consequently, in this limit,

$$
i_p\approx0.4958\,FAc^*D^{1/2}\left(\frac{\alpha Fv}{RT}\right)^{1/2},\qquad E_p=E^{0\prime}-\frac{RT}{\alpha F}\left[0.780+\ln\frac{\sqrt D}{k^0}+\frac12\ln\frac{\alpha Fv}{RT}\right],
$$

so $dE_p/d\log_{10}v=-(\ln10)RT/(2\alpha F)$ (about $-29.6/\alpha$ mV at 25 °C), and $|E_p-E_{p/2}|\approx1.857\,RT/(\alpha F)$, where $E_{p/2}$ is the potential at which $i=i_p/2$ before the peak.

## Context

The Nicholson–Shain analysis is the standard theory for diagnosing slow electron transfer by voltammetry, giving the transfer coefficient from peak shape and the scan-rate shift of the peak potential.

## Depends on

None.

## Proof depends on

None.

## Expansion

Laplace transformation gives $c_O(0,t)=c^*-(FA\sqrt{\pi D})^{-1}\int_0^ti(\tau)(t-\tau)^{-1/2}d\tau$; inserting the scaled current and $k_f(E(t))=k_f(E_i)e^{bt}$ into the surface condition yields the stated equation. It is a second-kind Volterra equation with weakly singular kernel and smooth positive coefficient $e^{u-s}$, so existence and uniqueness follow from standard Picard iteration in weighted sup norms. Since the equation depends on $s$ and $u$ only through $s-u$ once the lower limit is sent to $-\infty$, the limiting solution is a translate $Y(s-u)$, which gives the $v^{1/2}$ scaling of $i_p$ and, from $s_p=bt_p$ and $E_p=E_i-vt_p$, the logarithmic dependence of $E_p$ on $v$. The numerical constants $0.4958$, $0.780$ and $1.857$ are properties of $Y$. Key sub-lemmas: the limit $k_f(E_i)\to0$ with uniform convergence, unimodality of $Y$, and certified numerical evaluation of its peak value, peak location and half-peak width.

## Sources

- [R. S. Nicholson, I. Shain, Theory of stationary electrode polarography. Single scan and cyclic methods applied to reversible, irreversible, and kinetic systems, Anal. Chem. 36 (1964) 706–723](https://doi.org/10.1021/ac60210a007)
