# Additive interaction of four conditional risks

Let $G,E,Y$ take values in $\{0,1\}$, with $P(G=g,E=e)>0$ for all four pairs. Write $r_{ge}=P(Y=1\mid G=g,E=e)$, with the marker index first, and $d_g=r_{g1}-r_{g0}$. The **additive interaction contrast** for this orientation is

$$
A=d_1-d_0.
$$

## Interpretation and exercise

By the [four-risk expansion](additive-interaction-eq-four-risks.md), $A=r_{11}-r_{10}-r_{01}+r_{00}$. The [two-factor experimental-design convention](../../../../../Probability/nonparametric-survival/the-complete-randomization-assignment-law/factorial-designs/interaction-ab.md) uses half the same cross difference. Here the contrast is unhalved. It is a difference of **risk differences**, not the relative excess risk due to interaction (RERI), which divides this absolute contrast by a positive reference risk. Regroup the four terms to compare two exposure differences; $A=0$ precisely when they coincide. Reversing the exposure coding negates $A$; swapping the names of the two factors preserves the cross difference, but changes which within-group comparisons the reader makes. The definition needs no positive outcome risk and has no causal premise. In a complete aggregate table replace each conditional probability by the number of events divided by its cell total. If a cell is empty, its conditional risk is not supplied by the observations.

## Expansion

Statement prerequisites:

- [Risk conditional on a supported stratum](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/stratum-risk.md)

Proof prerequisites:

None. This is a definition.

## Sources

- VanderWeele and Knol (2014), [*A Tutorial on Interaction*, §1.2, Eqs. (1)–(2)](https://hsph.harvard.edu/wp-content/uploads/2024/10/InteractionTutorial_EM-1.pdf), the interaction contrast on the risk scale.
- Knol and VanderWeele (2012), [recommendations for presenting effect modification, Table 1 and steps 1–4](https://pmc.ncbi.nlm.nih.gov/articles/PMC3324457/), for reporting cell risks and within-stratum contrasts.
