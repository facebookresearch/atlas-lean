# Reporter diffusion model

For the [reporter mean model](is-reporter-solution.md), with transcription function $\tau$, translation rate $\alpha$ and degradation rates $\delta_m,\delta_p$, and measurement scales $s_M,s_P>0$: treating transcription, translation and degradation as birth and death events of individual molecules, measured in units proportional to molecule numbers, the source models the reporter by the Itô system

$$dM=\zeta_M\,dt+\sigma_M\,dW_M,\qquad dP=\zeta_P\,dt+\sigma_P\,dW_P,$$

with drifts equal to the net jump rates, $\zeta_M=\tau(t)-\delta_m M$, $\zeta_P=\alpha M-\delta_p P$, squared volatilities equal to the measurement scale times the total jump rates, $\sigma_M=s_M^{1/2}(\tau(t)+\delta_m M)^{1/2}$, $\sigma_P=s_P^{1/2}(\alpha M+\delta_p P)^{1/2}$, and independent Wiener processes $W_M,W_P$.

## Expansion

Each reaction channel contributes its rate to the drift with the sign of its stoichiometric change and the same rate to the variance per unit time, which yields $\tau+\delta_m M$ and $\alpha M+\delta_p P$; mRNA and protein events change different species, so the noise terms are independent. When molecules are measured in units $1/s$ of a molecule, each event changes the measured quantity by $s$, multiplying the variance by $s$ relative to the scaled rates, which is the factor $s_M^{1/2}$, $s_P^{1/2}$.

Statement prerequisites:

- [Is Reporter Solution](is-reporter-solution.md)

## Sources

- B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper, J. R. E. Davis, M. R. H. White, A. J. Millar, D. A. Rand, "Reconstruction of transcriptional dynamics from gene reporter data using differential equations", Bioinformatics 24 (2008), no. 24, 2901–2907. <https://doi.org/10.1093/bioinformatics/btn562>, PMCID PMC2639297. Section 2, Eq. (2).
