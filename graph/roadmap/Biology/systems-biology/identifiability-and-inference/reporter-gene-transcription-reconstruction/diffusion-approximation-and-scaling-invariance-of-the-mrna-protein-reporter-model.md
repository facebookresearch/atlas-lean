# Scaling invariance of the mRNA–protein reporter mean model

**Mean model (Eq. 1).** Let $M(t)$ and $P(t)$ be the abundances of a reporter mRNA and its protein, with a non-negative transcription function $\tau(t)$, translation rate $\alpha>0$ and degradation rates $\delta_m,\delta_p>0$:

$$\frac{dM}{dt}=\tau(t)-\delta_m M,\qquad \frac{dP}{dt}=\alpha M-\delta_p P.$$

**Scaling invariance.** If only $\tilde M=s_M M$ and $\tilde P=s_P P$ are observed for unknown factors $s_M,s_P>0$, then $(\tilde M,\tilde P)$ solves the same system with $\tilde\tau=s_M\tau$ and $\tilde\alpha=(s_P/s_M)\alpha$ and unchanged $\delta_m,\delta_p$. Hence from proportional measurements the degradation rates are invariant under the rescaling, while $\tau$ and $\alpha$ cannot be identified beyond the measurement scales.

## Sources

- B. Finkenstädt, E. A. Heron, M. Komorowski, K. Edwards, S. Tang, C. V. Harper, J. R. E. Davis, M. R. H. White, A. J. Millar, D. A. Rand, "Reconstruction of transcriptional dynamics from gene reporter data using differential equations", Bioinformatics 24 (2008), no. 24, 2901–2907. <https://doi.org/10.1093/bioinformatics/btn562>, PMCID PMC2639297. Section 2, Eq. (1).
