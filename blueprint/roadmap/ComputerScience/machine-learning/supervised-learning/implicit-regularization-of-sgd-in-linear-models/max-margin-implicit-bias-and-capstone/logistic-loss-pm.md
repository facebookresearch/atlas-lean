# Logistic Loss PM

The **empirical logistic loss** for `±1` labels: `logisticNLL` with the labels
recoded to `{0, 1}` via `(y + 1) / 2`, so the `k`-th term is
`log (1 + exp zₖ) - ((yₖ + 1) / 2) zₖ` with `z = X w`. For `yₖ = ±1` this equals
`ℓ(yₖ ⟨w, xₖ⟩)` with `ℓ(z) = log (1 + exp (-z))`.
