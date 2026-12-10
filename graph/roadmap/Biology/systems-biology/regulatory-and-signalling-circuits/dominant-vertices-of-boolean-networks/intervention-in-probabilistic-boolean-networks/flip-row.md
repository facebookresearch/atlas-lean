# Flip Row

One-row perturbation at state `x`: row `x` of `P` replaced by the row of the `g`-flipped
state `x̃ = flipGene g x` taken from the source matrix `Q`, as the rank-one update
`P + (Pi.single x 1) bᵀ` with `b y = Q x̃ y - P x y`. In `undesirableMass_cssdMono`, `Q` is the
original (uncontrolled) matrix `P 0`.
