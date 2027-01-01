# Negative risk-ratio interaction without sufficient-cause interaction

Let $G,E,A_0,A_1,A_2$ be mutually independent binary random variables with respective probabilities $0.2,0.5,0.005,0.015,0.015$ of equaling $1$. For $(i,j)\in\{0,1\}^2$, let $D_{ij}$ equal $1$ exactly when $A_0=1$, or both $i=1$ and $A_1=1$, or both $j=1$ and $A_2=1$. The observed disease outcome is $D=D_{GE}$. The baseline risk ratios for the joint law of $(G,E,D)$ satisfy $S_{RR}=\mathrm{RR}_{11}/(\mathrm{RR}_{10}\mathrm{RR}_{01})<1$, although the potential outcomes $D_{ij}$ exhibit no sufficient-cause interaction.

## Depends on

- [Disease risk ratio relative to neither exposure](cohort-baseline-risk-ratio.md)
- [Risk Ratio Interaction](case-only-interaction/risk-ratio-interaction.md)
- [Sufficient-cause interaction between two binary exposures](sufficient-cause-interaction.md)

## Proof depends on

- [Case Only Odds Ratio](case-only-interaction/case-only-odds-ratio.md)
- [Case-only odds ratio under population independence](case-only-interaction/risk-ratio-interaction-eq-case-only.md)

## Sources

- T. J. VanderWeele, S. Hernández-Díaz and M. A. Hernán, Case-only gene–environment interaction studies: when does association imply mechanistic interaction?, Genetic Epidemiology 34 (2010), 327–334, doi:10.1002/gepi.20484, Results, Negative Multiplicative Interaction but No Mechanistic Interaction; Appendix B, Derivation of the Numbers of Cases and Non-Cases in Table 2.
