# How a target mix changes a standardized risk difference

Fix four supported conditional risks $r_{ge}\in[0,1]$, marker index first. Let $A$ be their additive interaction. For each target fraction $w\in[0,1]$ put $R_e(w)=(1-w)r_{0e}+wr_{1e}$ and $D(w)=R_1(w)-R_0(w)$. For every $u,v\in[0,1]$, holding the four risks fixed and using each target's weights in both arms,

$$
D(v)-D(u)=(v-u)A.
$$

## Proof idea

Subtract the arm mixtures at a common weight: $D(w)=(1-w)d_0+wd_1$, where $d_g=r_{g1}-r_{g0}$. Subtract again at the two target weights and factor. At the endpoints the weights simply select the corresponding stratum. This is an identity of fixed arrays; using an observed array to speak about a different population additionally requires support for the requested comparisons and a justification for carrying the conditional risks across populations.

## Exercise: use different weights in the two arms

Suppose $r_{00}=r_{01}=1/4$ and $r_{10}=r_{11}=3/4$. Then both stratum differences and every common-weight $D(w)$ are zero. Instead weight group 1 by $3/4$ in the exposed arm and $1/4$ in the reference arm. The arm risks are $5/8$ and $3/8$, a difference of $1/4$. This is not the contrast of two arms in a common target.

## Depends on

- [Additive interaction of four conditional risks](four-cell-additive-contrast.md)

## Proof depends on

- [Additive interaction of four conditional risks](four-cell-additive-contrast.md)

## Sources

- Hernán and Robins, [*Causal Inference: What If*, January 2, 2025 text, §2.3 “Standardization”, §4.3, Fine Point 4.2 “Transportability” (p. 50) and Fine Point 4.3 “Collapsibility and the odds ratio”](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf). Standardization averages conditional risks with common weights; the population risk difference averages the stratum risk differences. Fine Point 4.2 uses the stratum proportions of the second population, not those of the source. It also explains why reweighting alone does not establish transportability. Subtracting that two-stratum formula at two weights gives the displayed identity. No causal identification theorem is needed for the subtraction.
- VanderWeele and Knol (2014), [*A Tutorial on Interaction*, §1.2, Eq. (2)](https://hsph.harvard.edu/wp-content/uploads/2024/10/InteractionTutorial_EM-1.pdf), for the absolute interaction contrast used as the coefficient.
