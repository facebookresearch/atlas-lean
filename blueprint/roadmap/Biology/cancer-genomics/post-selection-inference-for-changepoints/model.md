# Model

The model `M^{BS}_{1:k}(y) = {b̂_{1:k}(y), d̂_{1:k}(y)}` that `k` steps of binary segmentation
select from the data `y`, with the tie-breaking rule `rule` and `sign 0 = sign0`: the ordered
history of the locations and directions, step `ℓ` being its `ℓ`-th entry. A step is taken only
while some split point is free, so the run stops after `n - 1` steps: for `k ≤ n - 1` the history
has `k` entries (`length_model_of_le`), and for larger `k` it has only `n - 1`, so it selects no
`k` locations.
