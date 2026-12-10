# Bridged copy

For a read length `L`, a list `T` of zero-based read starting positions,
a position `c` and a length `ℓ`, `IsBridged L T c ℓ` holds when `t < c` and `c + ℓ < t + L` for
some `t ∈ T`: the positions `t, …, t + L - 1` of the read starting at `t` then include `c - 1`
and `c + ℓ`, the positions just before and just after the copy at `c, …, c + ℓ - 1`.

## Sources

- G. Bresler, M. Bresler and D. Tse, *Optimal assembly for high throughput shotgun sequencing*, BMC Bioinformatics 14 (Suppl 5) (2013), S18, Section "Lower bounds", Figure 5, where a subsequence is bridged exactly when some read covers at least one base on both of its sides, that is, arrives in the preceding interval of length `L - ℓ - 1`.
