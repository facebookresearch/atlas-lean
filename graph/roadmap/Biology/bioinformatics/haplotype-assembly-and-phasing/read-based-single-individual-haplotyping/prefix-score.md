# Prefix Score

For read data with nonempty covered rows and errors in `[0,1)`, any natural `k`,
alleles `h : ℕ → Bool` and origin-one set `r`, sum the site log-scores for `t < k`.
Only the first `k` alleles are used. A gap contributes zero, a zero probability contributes
`⊥`, and sites beyond the matrix contribute zero. Source: Kuleshov (2014), §§4.2–4.3;
this prefix form of the score is defined here.
