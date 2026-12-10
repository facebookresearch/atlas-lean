# Reporter diffusion model

For a non-negative transcription function $\tau$, translation rate $\alpha>0$ and degradation rates $\delta_m,\delta_p>0$ (the parameters of the [reporter mean model](is-reporter-solution.md)), and measurement scales $s_M,s_P>0$: treating transcription, translation and degradation as birth and death events of individual molecules, measured in units proportional to molecule numbers, the source models the reporter by the Itô system

$$dM=\zeta_M\,dt+\sigma_M\,dW_M,\qquad dP=\zeta_P\,dt+\sigma_P\,dW_P,$$

with drifts equal to the net jump rates, $\zeta_M=\tau(t)-\delta_m M$, $\zeta_P=\alpha M-\delta_p P$, squared volatilities equal to the measurement scale times the total jump rates, $\sigma_M=s_M^{1/2}(\tau(t)+\delta_m M)^{1/2}$, $\sigma_P=s_P^{1/2}(\alpha M+\delta_p P)^{1/2}$, and independent Wiener processes $W_M,W_P$.

Precisely: on a probability space with a filtration, $W_M,W_P$ are independent standard Wiener processes adapted to it, with increments independent of the past; $M,P$ are adapted processes indexed by times $t\ge 0$, with almost surely continuous paths, whose total jump rates $\tau(t)+\delta_m M(t)$ and $\alpha M(t)+\delta_p P(t)$ are almost surely non-negative at every time; and for each $t\ge 0$ the drifts are almost surely integrable on $[0,t]$, the volatilities are jointly measurable $L^2$ limits on $(0,t]\times\Omega$ of elementary adapted integrands, and almost surely $M(t)=M(0)+\int_0^t\zeta_M\,du+\int_0^t\sigma_M\,dW_M$ and $P(t)=P(0)+\int_0^t\zeta_P\,du+\int_0^t\sigma_P\,dW_P$ (Itô integrals).

## Sources

- B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper, J. R. E. Davis, M. R. H. White, A. J. Millar, D. A. Rand, "Reconstruction of transcriptional dynamics from gene reporter data using differential equations", Bioinformatics 24 (2008), no. 24, 2901–2907. <https://doi.org/10.1093/bioinformatics/btn562>, PMCID PMC2639297. Section 2, Eq. (2).
