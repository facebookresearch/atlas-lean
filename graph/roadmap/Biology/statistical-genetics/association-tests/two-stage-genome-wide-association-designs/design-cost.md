# Design Cost

The expected genotyping cost of a design `(p, q, c₁, c₂)`: the expectation of
`M n₁ κ₁ + #{i : |z₁ᵢ| > c₁} n₂ κ₂` under a given stage-one law of the first-stage statistics `z₁`
of all `M` markers, with stage sizes `n₁ = N_cases p + N_controls q` and
`n₂ = N_cases (1 − p) + N_controls (1 − q)`. The stage-one law covers associated markers too and
need not make markers independent, and the stage sizes are real numbers, integer sizes being a
special case. Stanhope and Skol (2012), PLoS ONE 7, e42367, set the problem up under their
allele-frequency model, with design parameters "the respective proportions of cases and controls
allocated to stage 1" and "the expected proportion of markers selected for follow-up in stage 2 if
no markers are associated with disease" (Methods).
