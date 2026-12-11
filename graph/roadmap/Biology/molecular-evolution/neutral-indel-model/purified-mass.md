# Indel-purified material in the tail

`purifiedMass F c ℓmin = Σ_{ℓ ≥ ℓmin} F ℓ * (ℓ - c ℓ)`, a `tsum`
over the tail `ℓ ≥ ℓmin`, with summands `0` below the cutoff and value `0` when
the series is not summable. In `neutral_overhang_bounds` it represents
indel-purified material when `F` counts selection-attributed segments and `c`
is their mean neutral overhang.
