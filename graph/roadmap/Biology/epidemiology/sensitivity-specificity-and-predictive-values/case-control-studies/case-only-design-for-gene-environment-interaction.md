# Exact identities for the case-only odds ratio without gene–environment independence

Let $G$ and $E$ be binary exposures and $D$ a binary disease, and arrange a cohort as in a $2 \times 2 \times 2$ table with cases $a, c, e, g$ and non-cases $b, d, f, h$ in the cells $(G, E) = (0,0), (1,0), (0,1), (1,1)$, all positive. Let $S_{RR} = \mathrm{RR}_{ge}/(\mathrm{RR}_g \mathrm{RR}_e)$ be the [risk-ratio interaction](case-only-interaction/risk-ratio-interaction.md) and $S_{OR} = \mathrm{OR}_{ge}/(\mathrm{OR}_g \mathrm{OR}_e)$ the [odds-ratio interaction](case-only-interaction/odds-ratio-interaction.md), and write the cell risks as $r_{00} = a/(a+b)$, $r_{10} = c/(c+d)$, $r_{01} = e/(e+f)$ and $r_{11} = g/(g+h)$. With no independence assumption,

$$\frac{a g}{c e} = S_{RR} \cdot \frac{(g+h)(a+b)}{(c+d)(e+f)}, \qquad S_{OR} = S_{RR}\,\frac{(1 - r_{10})(1 - r_{01})}{(1 - r_{11})(1 - r_{00})}.$$

The first identity says that the case-only odds ratio equals the risk-ratio interaction times the population odds ratio of $G$ and $E$, so a $G$–$E$ association in the population can make the case-only design wrongly indicate a multiplicative interaction (VanderWeele, Hernández-Díaz and Hernán 2010). The second identity, relating $S_{OR}$ to $S_{RR}$, is this page's own derivation, not stated in the cited sources. Under population independence of $G$ and $E$, the first identity makes the case-only odds ratio equal to $S_{RR}$ ([case-only odds ratio under population independence](case-only-interaction/risk-ratio-interaction-eq-case-only.md)). Together with it, the second identity gives that $S_{OR}$ equals the case-only odds ratio under [independence among the non-cases](case-only-interaction/odds-ratio-interaction-eq-case-only.md), not under population independence alone. The rare-disease agreement of $S_{OR}$ with $S_{RR}$ is the [rare-disease limit](case-only-interaction/tendsto-odds-ratio-interaction-rare.md); none of the three is restated here.

## Depends on


- [Risk-ratio interaction](case-only-interaction/risk-ratio-interaction.md)
- [Odds-ratio interaction](case-only-interaction/odds-ratio-interaction.md)
- [Joint mass of two binary variables](odds-ratio-collapsibility/mass-xz.md): with $m_{ijd}$ the mass at $(G,E,D)=(i,j,d)$, supply $p(i,d,j)=m_{ijd}$, so $X=G$, $Y=D$ and $Z=E$. The cell total is $t_{ij}=m_{ij0}+m_{ij1}$.
- [Stratum risk](odds-ratio-collapsibility/stratum-risk.md): $r_{ij}=m_{ij1}/t_{ij}$. Multiplying all masses by the same positive constant leaves this ratio unchanged.
- [Disease risk ratio relative to neither exposure](cohort-baseline-risk-ratio.md)
- [Case Only Odds Ratio](case-only-interaction/case-only-odds-ratio.md)

## Expansion

1. Complete the cohort cell model by specifying the three disease odds ratios relative to the doubly unexposed cell, distinguishing cohort non-cases from source-population controls. The [baseline risk ratios](cohort-baseline-risk-ratio.md) and the [case-only odds ratio](case-only-interaction/case-only-odds-ratio.md) are defined separately.
2. Derive $ag/(ce)=S_{RR}(g+h)(a+b)/((c+d)(e+f))$ by substituting the cell risks and canceling the cell totals, without assuming population independence. Appendix C states the quotient identity without this calculation.
3. Use the [definition of odds](odds-ratio-collapsibility/odds.md) to establish $\mathrm{OR}=\mathrm{RR}(1-r_{00})/(1-r)$ for each exposed cell of risk $r$, then derive the exact conversion between $S_{OR}$ and $S_{RR}$.
4. The [negative-interaction example](negative-interaction-without-mechanism.md) shows that $S_{RR}<1$ need not imply mechanistic interaction. The positive counterexample when an exposure can be preventive for some individuals, and the sufficient conditions for mechanistic interaction, are separate results: $S_{RR}>1$ under individual monotonicity, $S_{RR}>2$ under nonnegative average main effects without monotonicity, and $S_{RR}>1$ when both main-effect risk ratios exceed $2$. Keep the requirement that the observed exposure contrasts identify causal effects, and justify transferring the thresholds to the case-only odds ratio when the population exposure odds ratio is at most $1$.

## Proof depends on

- [Odds](odds-ratio-collapsibility/odds.md)

## Sources


- T. J. VanderWeele, S. Hernández-Díaz and M. A. Hernán, Case-only gene–environment interaction studies: when does association imply mechanistic interaction?, Genet. Epidemiol. 34 (2010), 327–334, section on statistical interaction. <https://doi.org/10.1002/gepi.20484>
- Original result: W. W. Piegorsch, C. R. Weinberg and J. A. Taylor, Non-hierarchical logistic models and case-only designs for assessing susceptibility in population-based case-control studies, Stat. Med. 13 (1994), 153–162. <https://doi.org/10.1002/sim.4780130206>
- T. J. VanderWeele, S. Hernández-Díaz and M. A. Hernán, Case-only gene–environment interaction studies: when does association imply mechanistic interaction?, Genetic Epidemiology 34 (2010), 327–334, doi:10.1002/gepi.20484, Appendix C, Relaxing the Independence Assumption.

