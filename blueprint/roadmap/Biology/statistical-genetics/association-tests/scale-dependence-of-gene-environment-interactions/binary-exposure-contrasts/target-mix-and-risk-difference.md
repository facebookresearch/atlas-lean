# A standardized risk difference averages stratum differences

Let $r_{ge}$ be the conditional risk in supported cell $(G=g,E=e)$, with recorded marker $G$ first and exposure $E$ second, both binary. Write $d_g=r_{g1}-r_{g0}$. For a target fraction $w\in[0,1]$ with $G=1$, standardize each arm to the same target shares: $R_e(w)=(1-w)r_{0e}+wr_{1e}$. The standardized risk difference $D(w)=R_1(w)-R_0(w)$ is

$$
D(w)=(1-w)d_0+wd_1.
$$

## Proof idea

Subtract the two standardized arm risks, keeping each stratum's weight unchanged. The terms weighted by $1-w$ give the group-0 difference and those weighted by $w$ give the group-1 difference. This is a descriptive contrast of supplied risks. Projecting it to a different population additionally requires supported comparisons and a justification for carrying the risks over; the formula does not establish that justification.

## Expansion

**Derived comparison of two targets.** Keep the four conditional risks fixed and let $u,v\in[0,1]$ be the fractions with $G=1$ in two targets. Write $A=d_1-d_0$ for the [additive interaction](four-cell-additive-contrast.md). Rewrite the one-target formula as $D(w)=d_0+w(d_1-d_0)$. Subtract its value at $u$ from its value at $v$:

$$
D(v)-D(u)=(v-u)A.
$$

Thus changing the mix has no effect on the standardized difference when the stratum differences agree. At the endpoint weights, the formula selects just one stratum. The two-target identity is a consequence of the one-target formula, not a separate claim about an observed population.

Statement prerequisites:

- [Risk conditional on a supported stratum](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/stratum-risk.md)

Proof prerequisites:

- [Risk conditional on a supported stratum](../../../../epidemiology/sensitivity-specificity-and-predictive-values/case-control-studies/odds-ratio-collapsibility/stratum-risk.md)

## Exercise: use different weights in the two arms

Suppose $r_{00}=r_{01}=1/4$ and $r_{10}=r_{11}=3/4$. Then both stratum differences and every common-weight $D(w)$ are zero. Instead weight group 1 by $3/4$ in the exposed arm and $1/4$ in the reference arm. The arm risks are $5/8$ and $3/8$, a difference of $1/4$. This is not the contrast of two arms in a common target.

## Sources

- Hernán and Robins, [*Causal Inference: What If*, January 2, 2025 text, §2.3 “Standardization” and Fine Point 4.2 “Transportability” (p. 50)](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf). Standardization uses the same target distribution for both arms. Fine Point 4.2 weights the stratum-specific measures by their shares in the second population and cautions that reweighting alone need not recover that population's causal effect.
- Huitfeldt, Stensrud and Suzuki, [“On the collapsibility of measures of effect in the counterfactual causal framework,” Emerging Themes in Epidemiology (2019), section “Risk difference,” Eq. (1)](https://pmc.ncbi.nlm.nih.gov/articles/PMC6322247/), explicitly give the weighted risk-difference formula for **potential-outcome** risks. Observed cell proportions are not automatically those risks.
- VanderWeele and Knol (2014), [*A Tutorial on Interaction*, §1.2, Eq. (2)](https://hsph.harvard.edu/wp-content/uploads/2024/10/InteractionTutorial_EM-1.pdf), defines the absolute interaction contrast used in the derived comparison.
