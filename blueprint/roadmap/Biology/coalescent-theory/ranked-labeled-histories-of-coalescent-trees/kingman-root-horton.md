# Root-Horton law for Kingman's coalescent

**Root-Horton law for Kingman's coalescent** (Kovchegov and Zaliapin, Theorem 23,
(186), (198) and the integral identity following (199)). For each positive order `j` the
number of order-`j` branches of a random-joining tree, divided by its `n + 1` leaves,
converges in probability as `n → ∞` to a positive finite constant `c j`. These same constants
are the half-integrals of the squared tail cluster densities `g j` on the nonnegative
half-line. The first density is `2/(t+2)` and the higher densities start at zero and obey
the triangular ODE, including a right derivative at zero. The inverse `j`-th roots of `c j`
tend to one exponent `R ∈ [2,4]`. The successive frequencies also satisfy the two-sided
bounds of Proposition 16(d,e). The paper's decimal `3.0438279…` is a numerical estimate,
not an exact value or a claim that successive frequency ratios converge.

Under the finite shape law, `whiteNoise_rootHorton_of_kingman` then gives Corollary 17:
normalizing the ordinary noise tree by its own leaf count gives `c (j+1) / c 2`, with the
same exponent `R`. The time scale in (198) is pair-merger rate `1/(n+1)`; waiting times do
not enter the shape law.
