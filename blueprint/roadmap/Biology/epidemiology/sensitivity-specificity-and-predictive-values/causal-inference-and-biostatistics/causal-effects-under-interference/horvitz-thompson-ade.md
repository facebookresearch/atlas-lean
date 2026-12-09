# Horvitz Thompson ADE

Horvitz–Thompson estimator of the average direct effect at assignment `w`:
`(1/n) ∑ i, (W i * Y i w / π i - (1 - W i) * Y i w / (1 - π i))`, where `W i` is one
if `w i` is true and zero otherwise. The observed outcome is `Y i w`.
