# With the crude difference in mortality, the procedure-attributable mortality is an excess probability of death

**With the crude difference in mortality, the procedure-attributable mortality is an excess
probability of death.** Let `μ` be a probability measure, `infected` the measurable event of
acquiring the infection within the `30` days after the procedure, of probability `I`, and `death`
the event of dying within those days. Let `R = P(death | infected) - P(death | not infected)` be
the crude (unadjusted) difference in mortality between infected and uninfected patients. Then the
procedure-attributable mortality `S = I R` is the excess of the probability of death over that of
an uninfected patient, `S = P(death) - P(death | not infected)`, by the law of total probability.
So, for all real `D` and `C`, the number needed to vaccinate with an added procedural risk is
`NNV_surgical = 1 / (P(death) - P(death | not infected) + 335 D C)`. A conditional probability
given an event of probability `0` is `0`.

The source's `R` is a confounder-adjusted estimate of the difference in mortality between
patients with and without the infection, which equals the crude difference only without
confounding; the source notes that the crude difference is likely to overestimate the mortality
attributable to the infection.

COVIDSurg Collaborative and GlobalSurg Collaborative, Br. J. Surg. 108 (2021), 1056–1063,
Methods, “Postoperative mortality attributable to SARS-CoV-2”.
