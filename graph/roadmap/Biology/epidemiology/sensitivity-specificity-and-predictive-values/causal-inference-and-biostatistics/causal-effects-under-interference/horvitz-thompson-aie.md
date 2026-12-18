# Horvitz Thompson AIE

Horvitz–Thompson estimator of the average indirect effect at assignment `w`:
`(1/n) ∑ i, ∑ j ≠ i with E i j, (W i * Y j w / π i - (1 - W i) * Y j w / (1 - π i))`,
where `W i` is one if `w i` is true and zero otherwise. Units `j` with `E i j = false`
contribute zero; the sum over `j` is divided by `n`, not by `n(n - 1)`. The observed
outcome is `Y j w`.
