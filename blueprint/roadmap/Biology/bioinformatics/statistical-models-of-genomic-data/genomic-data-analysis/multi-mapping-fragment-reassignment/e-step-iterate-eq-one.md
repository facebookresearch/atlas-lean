# A uniquely aligned fragment stays assigned to its transcript

Under the hypotheses of
`emStep_iterate_isDist` (probability vectors `π`, `θ` with positive entries, a positive mapping
quality for every fragment, `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`), if
`D.aligned i = {j}`, then the E-step weight of fragment `i` at `j` is `1` at every iterate.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Fragment reassignment mixture model" (likelihood of a uniquely aligned fragment) and "Parameter estimation and fragment reassignment by EM" (E-step display).
