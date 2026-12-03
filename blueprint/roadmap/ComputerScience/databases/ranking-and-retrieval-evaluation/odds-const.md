# Odds Const

Query-constant factor formula for the finite query `Q`:
`prior / (1 - prior) * ∏ t ∈ Q, (1 - p t) / (1 - u t)`. Under the hypotheses of `log_odds_eq`
(interior parameters and nonquery neutrality), this is the document-independent factor of
the posterior odds.
