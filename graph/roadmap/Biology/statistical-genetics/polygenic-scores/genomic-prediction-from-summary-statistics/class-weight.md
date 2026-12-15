# Weight of a genotype class

For functions `w : ι → ℝ` and `g : ι → Fin 3` on a
finite type `ι`, and `k : Fin 3`,

`classWeight w g k` is $\sum_{i \,:\, g(i) = k} w_i$.

## Sources

- introduced here, for the class sum $W_{t,k}$ of R. Ohta, Y. Tanigawa, Y. Suzuki, M. Kellis and S. Morishita, *A polygenic score method boosted by non-additive models*, Nature Communications 15 (2024) 4433 (the published version, read on PubMed Central, PMC11522481), Methods, Algorithm 1, step 1, which is stated there for the sample weights $w_{t,i}$ and the genotypes $G_t(x_i) \in \{0, 1, 2\}$ of the individuals at a variant.
