# The EM iterates stay in the simplex

Let `π` and `θ` be probability vectors with `π j > 0`
and `θ j > 0` for every `j`, suppose every fragment `i` has some `j` with `D.q i j > 0`, and
suppose `0 < card ι + ∑ k, D.a k` and `0 < ∑ i, y i + ∑ k, D.b k`. Then for every `n` both
components of the `n`-th iterate `D.emStep^[n] (π, θ)` are probability vectors and every
fragment factor `D.fragmentLik` at that iterate is positive.

## Sources

- M. L. Bendall et al., *Telescope: Characterization of the retrotranscriptome by accurate estimation of transposable element expression*, PLoS Comput. Biol. 15 (2019) e1006453, <https://doi.org/10.1371/journal.pcbi.1006453>, Methods, "Parameter estimation and fragment reassignment by EM", E-step and M-step displays.
