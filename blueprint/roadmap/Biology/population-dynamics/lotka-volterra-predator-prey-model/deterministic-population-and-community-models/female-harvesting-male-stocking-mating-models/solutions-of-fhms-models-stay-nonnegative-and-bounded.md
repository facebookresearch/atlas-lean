# Solutions of FHMS models stay nonnegative and bounded

This page concerns the female harvesting–male stocking (FHMS) mating models, without and with a weak Allee effect in females. It asks whether their solutions remain biologically meaningful: nonnegative and bounded.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m\ge0$, female birth fraction $r\in(0,1)$, mating rate $\alpha>0$, harvesting rate $h\ge0$ and stocking rate $0\le s<1$, the FHMS model is

$$\frac{df}{dt}=r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{dm}{dt}=(1-r)\alpha fm(1-f-m)+(s-1)m .$$

A *weak Allee effect* in females replaces the mating term $fm$ by $f^2m$:

$$\frac{df}{dt}=r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{dm}{dt}=(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

**Theorem.** In both models, every solution with $f(0)>0$ and $m(0)>0$ stays nonnegative, and every solution is contained in a bounded subset of the closed quadrant $\{(f,m):f\ge0,\ m\ge0\}$.

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 2.3, Lemmas 1 and 2 (model without Allee effect, recalled from Lyu et al.), and Section 3, Lemmas 6 and 7 with the proof in Appendix B.1 (model with weak Allee effect), <https://doi.org/10.48550/arXiv.2006.10115>.
