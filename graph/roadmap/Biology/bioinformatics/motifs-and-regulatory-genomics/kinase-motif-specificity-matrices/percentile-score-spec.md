# Range and reparametrization invariance of kinase percentile scores

**Range and reparametrization invariance of kinase percentile scores** (Johnson et al. 2023,
Methods, "Substrate scoring" and "Kinase enrichment analysis"). Let `R` be the randomized
residues, `q` a background and `ref : Fin n → J → A` a reference set of `n` sites, and write
`F_X` for the empirical distribution function of a sample `X : Fin n → ℝ`
(`ProbabilityTheory.empCDF`). Then:

1. for every kinase, with densitometry matrix `P`, and every peptide `s`, the percentile score
   `percentileScore P R q ref s` lies in `[0, 100]`;
2. for a panel of `K` kinases with densitometry matrices `P k`, `k : Fin K`, and maps
   `φ k : ℝ → ℝ` that are each strictly increasing, the ordering of the kinases by their percentile
   scores at any peptide `s` is the same whether the percentile scores are computed from the raw
   scores `S_k = substrateScore (P k) R q` or from the reparametrized scores `φ k ∘ S_k`: for all
   `k l : Fin K`, `100 * F_{X_k} (φ k (S_k s)) ≤ 100 * F_{X_l} (φ l (S_l s))` if and only if
   `percentileScore (P k) R q ref s ≤ percentileScore (P l) R q ref s`, where
   `X_k i = φ k (S_k (ref i))` are the reparametrized scores of the reference set.
