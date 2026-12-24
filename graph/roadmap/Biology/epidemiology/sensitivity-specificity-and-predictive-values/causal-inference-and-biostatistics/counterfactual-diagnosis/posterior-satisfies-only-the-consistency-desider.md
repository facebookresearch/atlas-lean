# Posterior satisfies only the consistency desideratum

This page asks how the posterior probability of a disease, the measure that associative diagnosis uses to rank diseases, fares against three minimal desiderata for any measure that ranks how likely a disease is to be causing a patient's symptoms.

**Setting.** A diagnostic Bayesian network has binary risk factors $R$, diseases $D_j$ and symptoms $S$. The evidence $\mathcal{E}$ consists of the present symptoms $S_{+}$, the absent symptoms $S_{-}$ and the observed risk factors. The posterior of disease $D$ is $P(D = 1 \mid \mathcal{E})$, the probability that $D$ is present given the evidence $\mathcal{E}$.

**Definitions.** A diagnostic measure assigns to each disease $D$ and evidence $\mathcal{E}$ a score that ranks the likelihood that $D$ is causing the patient's present symptoms. The three desiderata for such a measure are: (i) the score is proportional to the posterior probability of the disease (consistency); (ii) the score vanishes for a disease that cannot cause, directly or indirectly, any present symptom (causality); (iii) the score favors diseases that explain more of the present symptoms (simplicity).

**Proposition.** The posterior $P(D = 1 \mid \mathcal{E})$ satisfies only (i): it satisfies consistency and violates causality and simplicity.

## Depends on

None.

## Proof depends on

None.

## Remarks

The source's claims beyond the statement above. Ranking by posterior asks which disease the patient most likely has; ranking by a counterfactual asks which disease best explains the symptoms, which is the clinical question when common comorbidities are probable but explain nothing (Richens–Lee–Johri, Introduction, "Associative diagnosis", Example 1 and the paragraph before it).

## Sources

- J. G. Richens, C. M. Lee, S. Johri, "Improving the accuracy of medical diagnosis with causal machine learning", Nature Communications 11 (2020), Introduction ("Associative diagnosis", Example 1), Results, section "Principles for diagnostic reasoning" (remark after the three desiderata), <https://doi.org/10.1038/s41467-020-17419-7> (PMC7419549).
