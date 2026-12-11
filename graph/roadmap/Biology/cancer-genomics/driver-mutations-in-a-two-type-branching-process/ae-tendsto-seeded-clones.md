# Large-time number of mutants seeded by a deterministic source

Let `f` be nonnegative on
`[0, ∞)`, right-continuous at every `t ≥ 0` with a left limit at every `t > 0`, and let
`x > 0`, `δ > 0`, `r ≥ 0` with `f(t) / (t^r e^{δ t}) → x` as `t → ∞`. For clone rates `b`, `d`
with `λ = b - d`, almost surely under `seedInputMeasure b d` the population
`Z(t) = seededClones f b d ω t` satisfies `Z(t) / (t^r e^{δ t}) → x / (δ - λ)` if `λ < δ`, and
`Z(t) / (t^{r+1} e^{δ t}) → x / (r + 1)` if `λ = δ`; if `δ < λ`, there is an integrable random
variable `V` with mean `∫_0^∞ e^{-λ s} f(s) ds` such that almost surely `0 < V` and
`e^{-λ t} Z(t) → V`.

## Sources

- M. D. Nicholson, D. Cheek, T. Antal, "Sequential mutations in exponentially growing populations", *PLOS Computational Biology* 19(7) (2023), e1011289, Methods, Lemma 1.
