# Residual sum of squares of the nearest-selected-exon model

For a function
`f : ℝ → ℝ → ℕ → ℝ`, natural numbers `n` and `I k` for `k < n`, real numbers $\mathrm{obs}_k$ for
`k < n` and `l k i` and `r k i` for `k < n` and `i < I k`, a natural number $t$ and real numbers
$p_0$, $s$ and $\mu$, the number $\sum_k (\mathrm{obs}_k - p_0 g_k)^2$, where $g_k$ =
`nearestSiteFactor f μ (l k) (r k) s t`.

## Sources

- introduced here, for the residual sum of squares $\mathrm{RSS}$ of I. Jurić, S. Aeschbacher and G. Coop, *The strength of selection against Neanderthal introgression*, PLoS Genetics 12 (2016) e1006340, Methods ("Inference procedure"), Eq (6), which is stated there for the observed frequencies $p_{\ell,n}$ of introgressed alleles at $n_l$ sites and the factors $g_\ell$ of Eq (5).
