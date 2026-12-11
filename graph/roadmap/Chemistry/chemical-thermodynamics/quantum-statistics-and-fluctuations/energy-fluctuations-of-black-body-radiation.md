# Energy fluctuations of black-body radiation

At each positive frequency, the thermal derivative of Planck's spectral energy density splits into a term linear in the density and a term quadratic in it. In the continuum model of independent thermal radiation modes, the sum is the energy variance per unit volume per unit frequency. For a finite frequency band, both terms must be integrated over the band.

Let $h,c,k>0$. For $\nu,T>0$ let

$$\rho(\nu,T)=\frac{8\pi h\nu^3}{c^3}\,\frac1{e^{h\nu/kT}-1},\qquad \rho_W(\nu,T)=\frac{8\pi h\nu^3}{c^3}e^{-h\nu/kT},\qquad \rho_{RJ}(\nu,T)=\frac{8\pi\nu^2kT}{c^3}$$

be the Planck, Wien and Rayleigh–Jeans spectral energy densities. Then at every $\nu,T>0$:

$$kT^2\partial_T\rho=h\nu\rho+\frac{c^3}{8\pi\nu^2}\rho^2,\qquad kT^2\partial_T\rho_W=h\nu\rho_W,\qquad kT^2\partial_T\rho_{RJ}=\frac{c^3}{8\pi\nu^2}\rho_{RJ}^2.$$

**Physical reading.** Assume independent canonical photon modes at temperature $T$, with continuum mode density $g(f)=8\pi f^2/c^3$ per unit volume per unit frequency (both polarizations). For volume $V>0$ and a fixed band $B=[a,b]$ with $0<a<b$, the model assigns the band energy $E_B$ mean and variance

$$\langle E_B\rangle=V\int_a^b\rho(f,T)\,df,\qquad \operatorname{Var}(E_B)=V\int_a^b\left(hf\,\rho(f,T)+\frac{c^3}{8\pi f^2}\rho(f,T)^2\right)df.$$

For $B=[\nu,\nu+\delta]$ the mean and variance per $V\delta$ tend to the two respective integrands at $\nu$ as $\delta\downarrow0$. Multiplying an integrand at the left endpoint by the bandwidth is a narrow-band approximation, not an identity at positive bandwidth. A finite cavity has discrete modes; the continuum expressions are not exact counts or sums over its spectrum.

## Informally uses

- [Heat capacity as energy variance over kT²](../canonical-ensemble-of-a-finite-system/heat-capacity-eq-energy-variance-div.md), which rewrites the variance definition of canonical heat capacity in terms of $T$. Identifying it with $\partial_T\langle E\rangle$ uses the canonical fluctuation formula.

## Sources

- A. Einstein, Zum gegenwärtigen Stande des Strahlungsproblems, *Physikalische Zeitschrift* 10 (1909) 185–193. English translation: On the Present Status of the Radiation Problem (1909), in D. K. Buchwald and T. Sauer (eds.), *The Essential Einstein: Scientific Writings*, Princeton University Press (2025) 147–165, [doi:10.1515/9780691272184-010](https://doi.org/10.1515/9780691272184-010).
- S. Varró, Einstein's fluctuation formula. A historical overview, *Fluctuation and Noise Letters* 6 (2006) R11–R46, [doi:10.1142/S0219477506003379](https://doi.org/10.1142/S0219477506003379); [arXiv:quant-ph/0611023v1](https://arxiv.org/abs/quant-ph/0611023v1), Eqs. (3), (5), (10)–(14) and the differential mode count immediately after (14); Section 3.3 on the particle and wave interpretations. The finite-band integrals above are the continuum consequence of the spectral formula.
- F. E. Irons, Reappraising Einstein's 1909 application of fluctuation theory to Planckian radiation, *American Journal of Physics* 72 (2004) 1059–1067, [doi:10.1119/1.1767098](https://doi.org/10.1119/1.1767098).
