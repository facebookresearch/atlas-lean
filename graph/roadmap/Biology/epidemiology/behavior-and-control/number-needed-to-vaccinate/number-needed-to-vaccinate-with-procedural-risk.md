# Number needed to vaccinate with an added procedural risk

Let $D$ denote daily community incidence, $C$ the case fatality, $I$ the probability of infection in the first $30$ days after the procedure, and $R$ the excess postoperative mortality attributable to infection. Write $S=IR$ for the mortality attributed to infection in that window. For a vaccine that removes the infection risk, the model uses $S+335DC$ as the expected number of infection deaths per person-year and defines

$$\mathrm{NNV}_{\text{surgical}}=\frac{1}{S+335DC}.$$

For comparison, without the procedure the model uses $365DC$, giving $\mathrm{NNV}_{\text{community}}=1/(365DC)$. Both formulas take arbitrary real inputs $D,C,I,R$; division by zero is defined to give zero.

See the [surgical upper bound for $S\ge0$ and $D,C>0$](number-needed-to-vaccinate-le-one-div.md), [monotonicity of the two numbers](strict-anti-on-community-number-needed-t.md), [formula for their ratio](community-div-number-needed-to-vaccinate.md) and [strict decrease of the ratio in positive $D$ when $S,C>0$](strict-anti-on-community-div-number-need.md).

## Sources

- COVIDSurg Collaborative and GlobalSurg Collaborative, "SARS-CoV-2 vaccination modelling for safe surgery to save lives: data from an international prospective cohort study", British Journal of Surgery 108 (2021), 1056–1063, Methods, "Modelling strategy" (the two displayed NNV equations) and "Postoperative mortality attributable to SARS-CoV-2" ($S = I \times R$), <https://doi.org/10.1093/bjs/znab101>, PMCID PMC7995808.
