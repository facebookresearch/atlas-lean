# Daily At

Linear interpolation of a sequence `daily` recorded on days `k + 1`: `daily 0` for `t ≤ 1`, and
otherwise `(1 - w) daily k + w daily (k + 1)` with `k = ⌊t - 1⌋` and `w = t - 1 - k`. Before day
`1`, the first value is held constant; no independent prehistory is supplied.
