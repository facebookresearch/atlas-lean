# Economy

Household data for a numeraire-asset economy: each `h : Fin (H + 1)` has a nonnegative
state-contingent endowment `endowment h : Fin (S + 1) → Fin (L + 1) → ℝ≥0` and a utility
function `utility h : Consumption S L → WithBot ℝ`, whose values are real numbers or
negative infinity. The asset-return matrix is supplied separately.
