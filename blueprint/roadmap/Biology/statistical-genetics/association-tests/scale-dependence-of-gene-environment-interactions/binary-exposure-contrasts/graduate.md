# Genes and Environment: changing the scale and the target population

An exposure contrast averaged over one marker distribution need not carry over to another. This course identifies the coefficient of that change, then asks what happens when a needed comparison is unsupported or the exposure label changes meaning.

## Entry and objectives

Bring regression with link functions, study design and conditional expectation. From the [undergraduate course](undergraduate.md) bring a fixed endpoint, the four risks indexed by **(marker, exposure)**, the stratum risk differences and ratios, and the distinction between a missing outcome and a zero. The goal is to derive a scale-specific coefficient, standardize conditional contrasts, and state exactly when those calculations identify something outside the source table.

[UW EPI 517 / PHG 511, Spring 2022](https://iphg.biostat.washington.edu/sites/default/files/courses/syllabus/2022_SPR_PHG_511.pdf), learning objective 4 and week 6, lectures 11–12, motivates the study-design comparison. [UC Irvine PUBHLTH 264](https://sites.uci.edu/e3lab/teaching/) motivates considering exposures in context. These course descriptions set scope; the methods sources below supply the mathematical models.

## 1. Fit the four cell means on a named scale

Write $r_{ge}$ for a conditional risk. For any real-valued link $h$ defined on the four risks, solve the saturated binary model $h(r_{ge})=a+bg+ce+tge$. Evaluate it at the four corners and subtract: $t=h(r_{11})-h(r_{10})-h(r_{01})+h(r_{00})$. No distributional fit or rare-outcome approximation is needed for this identity. It describes the four means, not the coefficient from an arbitrary adjusted regression.

**Exercise.** Take $r_{00}=1/10$, $r_{10}=1/5$, $r_{01}=3/10$, $r_{11}=3/5$. The identity link gives $t=1/5$. For the log link all four risks must be positive: $t=\log(1)=0$ because the risk cross-ratio is one. For the logit link all four must also be below one. The odds in the same order are $1/9,1/4,3/7,3/2$, so $\exp(t)=(3/2)(1/9)/[(1/4)(3/7)]=14/9$. A null log-risk coefficient need not be a null log-odds coefficient. See VanderWeele and Knol (2014), [*A Tutorial on Interaction*, §§1.3–1.4, in particular Eq. (9)](https://hsph.harvard.edu/wp-content/uploads/2024/10/InteractionTutorial_EM-1.pdf). The [Atlas scale-dependence results](../README.md) concern transformed phenotypes and fitted genetic slopes under different hypotheses. They are not proofs of this binary-risk example or findings about a real marker.

## 2. Standardize with common weights: worked capstone

Prerequisite: the two conditional differences from the exit ticket. Let $w$ be the target fraction with the **recorded** $G=1$, $0\le w\le1$. To project source risks, assume the same definitions, horizon and conditional risks in the target on all positive-weight strata; this is a carry-over assumption, not an observation. Use the **same** weights for both exposure arms: $R_e(w)=(1-w)r_{0e}+wr_{1e}$. By distributing the subtraction,

$$
D(w)=R_1(w)-R_0(w)=(1-w)(r_{01}-r_{00})+w(r_{11}-r_{10})=\frac{1+w}{5}.
$$

The last equality uses this table only. At $w=1/4$, $R_1=3/8$ and $R_0=1/8$, giving $D=1/4$. At $w=3/4$, $R_1=21/40$ and $R_0=7/40$, giving $D=7/20$. The standardized difference changed by $1/10$ although no conditional risk changed. More generally, for any two target weights the change is their difference times the additive interaction: prove the [target-mix identity](target-mix-and-risk-difference.md). Ordinary exposed and unexposed averages need not use common weights. See Hernán and Robins, [*What If*, §2.3](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf).

## 3. Ask whether a causal reading is justified

Prerequisite: standardize descriptively first. Only for this question, posit a well-defined exposure contrast over the same window, with potential outcomes $Y(0),Y(1)$ for the same endpoint and no interference. Within one population require **consistency** ($Y=Y(e)$ on $E=e$); **conditional exchangeability** ($Y(e)$ independent of $E$ given $G$, for each arm); and **positivity** ($P(E=e\mid G=g)>0$ for each arm in every positive-weight stratum). Neither a marker label nor its interaction term supplies exchangeability. If relevant common causes remain within marker groups, conditioning on $G$ is insufficient.

Expand a potential-outcome mean over $G$. In each supported stratum exchangeability allows conditioning on the arm, and consistency replaces the potential outcome with the observed outcome. Subtract the two arms. Follow the [identification course](../../../../../Probability/causal-inference/standardization-identification-under-conditional/README.md) and its [finite-covariate ATE theorem](../../../../../Probability/causal-inference/standardization-identification-under-conditional/integral-sub-eq-sum-standardized.md) for the joint-ignorability version. For cross-population causal projection, equality of the relevant conditional **potential-outcome means** in source and target (or justified identifying conditions in both plus matching observed risks) is an additional requirement. No intervention on $G$ is involved. Source: [*What If*, §§3.1–3.5](https://miguelhernan.org/s/hernanrobins_WhatIf_2jan25.pdf).

**Remove support.** In a different source population $G=1$ occurs, but $E=1$ is impossible in that stratum. Retain the three supported risks above and target $w=3/4$. If $q$ is the unobserved risk under that exposure for $G=1$, the projected difference is $(1-w)/5+w(q-1/5)$. Both $q=1/5$ and $q=3/5$ leave the observed law unchanged: one can assign either mean to the unobserved potential outcome without changing the three observed cells. They yield $1/20$ and $7/20$ respectively. This is structural non-support, not the chance of seeing an empty cell in a small sample. Reusing $7/20$ would be extrapolation.

## 4. Change what is measured

Prerequisite: finite conditional expectation and Bayes' rule. Distinguish the reference exposure $E$ from its recording $E^*$. In each marker group suppose the reference arms are equally prevalent and the binary label has sensitivity and specificity both $s$, independent of the outcome conditional on $(G,E)$. Partition on true exposure. Among records labeled 1 the reference positives have fraction $s$; among those labeled 0 they have fraction $1-s$. Thus the recorded risk difference is $(2s-1)d_g$. The [balanced-recording result](symmetric-exposure-error.md) derives the posterior weights and tests the balance hypothesis. Keogh et al. (2020), [STRATOS Part 1, §2.2, Eq. (4)](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf), specifies the misclassification model. The factor above is a derivation for this special design, not a general attenuation rule.

**Sensitivity exercise.** For $s=3/4$ the four recorded risks, in $(00,10,01,11)$ order, are $0.15,0.30,0.25,0.50$. Their exposure differences are $0.10$ and $0.20$. Standardizing these recorded comparisons at $w=3/4$ gives $7/40$, not $7/20$. No reference-exposure risk has changed. Test the limiting cases $s=1$ (no change) and $s=1/2$ (both differences disappear).

**Frontier question (empirical transport, not an open theorem).** Can a calibration study in one population support using the same misclassification matrix in another? This question is motivated by the validation-study designs in Keogh et al. (2020), [§4](https://shawstat.org/wp-content/uploads/2021/03/STRATOS-ME-GuideancePart1-SIM2020.pdf). It needs comparable windows and reference measurements, group-specific aggregate cross-tabs from both populations with uncertainty, and a check of outcome-dependent errors. Algebra can propagate specified matrices, not certify which matrix a new population has.
