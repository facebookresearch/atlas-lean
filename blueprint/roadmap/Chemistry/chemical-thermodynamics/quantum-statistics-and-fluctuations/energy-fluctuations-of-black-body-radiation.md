# Energy fluctuations of black-body radiation

The energy variance of thermal radiation in a frequency band is the sum of a particle term $h\nu\rho$ and a wave term $c^3\rho^2/(8\pi\nu^2)$. Wien's law produces only the first and the Rayleigh–Jeans law only the second; Planck's law needs both.

Let $h,c,k>0$. For $\nu,T>0$ let

$$\rho(\nu,T)=\frac{8\pi h\nu^3}{c^3}\,\frac1{e^{h\nu/kT}-1},\qquad \rho_W(\nu,T)=\frac{8\pi h\nu^3}{c^3}e^{-h\nu/kT},\qquad \rho_{RJ}(\nu,T)=\frac{8\pi\nu^2kT}{c^3}$$

be the Planck, Wien and Rayleigh–Jeans spectral energy densities. Then for all $\nu,T>0$:

$$kT^2\frac{\partial\rho}{\partial T}=h\nu\,\rho+\frac{c^3}{8\pi\nu^2}\,\rho^2,\qquad kT^2\frac{\partial\rho_W}{\partial T}=h\nu\,\rho_W,\qquad kT^2\frac{\partial\rho_{RJ}}{\partial T}=\frac{c^3}{8\pi\nu^2}\,\rho_{RJ}^2 .$$

**Physical reading.** Let radiation in a cavity region of volume $V$ exchange energy with a much larger enclosure at temperature $T$, and let $E$ be the radiant energy in $V$ with frequency in $[\nu,\nu+\Delta\nu]$, so $\langle E\rangle=\rho V\Delta\nu$. If $E$ is distributed as in the canonical ensemble, the energy-fluctuation formula $\langle(E-\langle E\rangle)^2\rangle=kT^2\,\partial\langle E\rangle/\partial T$ and the first identity give

$$\langle(E-\langle E\rangle)^2\rangle=\Big(h\nu\,\rho+\frac{c^3}{8\pi\nu^2}\rho^2\Big)V\Delta\nu .$$

The first term is the variance of a Poisson number of independent quanta of energy $h\nu$; the second is the variance from interfering classical waves.

## Depends on

None.

## Proof depends on

None.

## Informally uses

- [Heat capacity as energy variance over kT²](../canonical-ensemble-of-a-finite-system/heat-capacity-eq-energy-variance-div.md), which writes the canonical heat capacity, defined from the energy variance, as $\operatorname{Var}(E)/(kT^2)$; the physical reading also uses that it equals $\partial\langle E\rangle/\partial T$.

## Expansion

With $x=h\nu/(kT)$ and $A=8\pi h\nu^3/c^3$, $kT^2\,\partial_T\rho=h\nu A\,e^x/(e^x-1)^2$, while $h\nu\rho+c^3\rho^2/(8\pi\nu^2)=h\nu A\,[(e^x-1)+1]/(e^x-1)^2$, using $Ac^3/(8\pi\nu^2)=h\nu$. The Wien and Rayleigh–Jeans identities are one-line derivatives. Per mode: the band holds $8\pi\nu^2V\Delta\nu/c^3$ modes, each with mean occupation $\bar n=1/(e^x-1)$, and the identity says the occupation variance is $\bar n+\bar n^2$. The canonical formula itself is $\partial_\beta\langle E\rangle=-\operatorname{Var}E$ with $\beta=1/(kT)$. Varró (arXiv version) states the Planck and Wien densities (eqs. (3) and (5)), Einstein's formula in its original form (eq. (10)), the per-mode variance and the canonical formula (eqs. (11)–(14)), and that the Wien law gives only the first term and the Rayleigh–Jeans law only the second; his Section 3.3 reads the two terms as particle-like and wave-like fluctuations.

## Sources

- A. Einstein, Zum gegenwärtigen Stande des Strahlungsproblems, *Physikalische Zeitschrift* 10 (1909) 185–193. English translation: On the Present Status of the Radiation Problem (1909), in D. K. Buchwald and T. Sauer (eds.), *The Essential Einstein: Scientific Writings*, Princeton University Press (2025) 147–165, [doi:10.1515/9780691272184-010](https://doi.org/10.1515/9780691272184-010).
- S. Varró, Einstein's fluctuation formula. A historical overview, *Fluctuation and Noise Letters* 6 (2006) R11–R46, [doi:10.1142/S0219477506003379](https://doi.org/10.1142/S0219477506003379); open version [arXiv:quant-ph/0611023v1](https://arxiv.org/abs/quant-ph/0611023v1), eqs. (3), (5) and (10)–(14), and Section 3.3.
- F. E. Irons, Reappraising Einstein's 1909 application of fluctuation theory to Planckian radiation, *American Journal of Physics* 72 (2004) 1059–1067, [doi:10.1119/1.1767098](https://doi.org/10.1119/1.1767098).
