# Extinction state of FHMS models is locally asymptotically stable

This page concerns the female harvesting–male stocking (FHMS) mating models, without and with a weak Allee effect in females. It asks whether the invader-free state attracts nearby populations.

**Model.** The female-harvesting, male-stocking (FHMS) strategy mimics the Trojan Y chromosome biocontrol by removing females and adding males of an invasive species. In dimensionless form, with female and male densities $f,m\ge0$, female birth fraction $r\in(0,1)$, mating rate $\alpha>0$, harvesting rate $h\ge0$ and stocking rate $0\le s<1$, the FHMS model is

$$\frac{df}{dt}=r\alpha fm(1-f-m)-(1+h)f,\qquad \frac{dm}{dt}=(1-r)\alpha fm(1-f-m)+(s-1)m .$$

A *weak Allee effect* in females replaces the mating term $fm$ by $f^2m$:

$$\frac{df}{dt}=r\alpha f^2m(1-f-m)-(1+h)f,\qquad \frac{dm}{dt}=(1-r)\alpha f^2m(1-f-m)+(s-1)m .$$

**Theorem.** In both models, the Jacobian at the extinction state $E_0=(0,0)$ has eigenvalues $-(1+h)$ and $s-1$, so, since $0\le s<1$, $E_0$ is locally asymptotically stable (for $s>1$ it would be unstable).

## Sources

- Eric Takyi, Joydeb Bhattacharyya, Rana D. Parshad and Matthew A. Beauregard, "Mimicking the TYC strategy: Weak Allee effects, and a nonhyperbolic extinction boundary", arXiv:2006.10115 (2020), Section 3.1, Lemma 8 (model with weak Allee effect), and Appendix A, Lemma 13 (model without Allee effect), <https://doi.org/10.48550/arXiv.2006.10115>.
