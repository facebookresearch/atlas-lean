# Saddle-node bifurcation in harvesting with weak Allee

This page concerns the female harvesting–male stocking (FHMS) mating model with a weak Allee effect in females. It asks how increasing the harvesting rate removes the invader.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. With a *weak Allee effect* in females, in dimensionless form, with female and male densities $f,m\ge0$, female birth fraction $r\in(0,1)$, mating rate $\alpha>0$, harvesting rate $h\ge0$ and stocking rate $0\le s<1$, the model is

$$\frac{df}{dt}=r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{dm}{dt}=(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

Its coexistence equilibria are $E_i^*=(f_i^*,\mu f_i^*)$ with $\mu=(1-r)(1+h)/(r(1-s))$ and $f_i^*$ a positive root of $G(f)=f^3-\frac{1}{1+\mu}f^2+\frac{1+h}{r\alpha\mu(1+\mu)}$, and $J_i^*$ denotes the Jacobian of the right-hand side at $E_i^*$.

**Theorem.** As the harvesting rate $h$ increases through the critical value $h^*$ at which $\det J^*=0$ at the double root $E^*=\big(\tfrac{2}{3(1+\mu)},\tfrac{2\mu}{3(1+\mu)}\big)$ of $G$, the two coexistence equilibria collide and disappear in a saddle-node bifurcation, and the invader is eliminated.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 3.1, Lemma 9, with the proof in Appendix B.2, <https://doi.org/10.48550/arXiv.2006.10115>.
