# Log-likelihood of variant proportions in pooled viral sequencing

**Log-likelihood of variant proportions in pooled viral sequencing** (Valieris et al. 2021,
Lemma 1). For an `s × v` signature matrix `P`, alternate and reference read counts `ca i` and
`cr i` at each site `i` and proportions `w`,
`ℓ(w) = ∑ i, (ca i * log ((P *ᵥ w) i) + cr i * log (1 - (P *ᵥ w) i))`, where
`(P *ᵥ w) i = ∑ j, P i j * w j` and `log` is `Real.log`, with `log 0 = 0` and
`log x = log |x|`.
