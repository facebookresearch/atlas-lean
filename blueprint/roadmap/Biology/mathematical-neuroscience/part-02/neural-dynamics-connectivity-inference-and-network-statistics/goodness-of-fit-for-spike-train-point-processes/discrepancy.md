# Discrepancy

For a finite family `H` of bandwidths, `A(h)` is the supremum over `h' ∈ H` of
`max(0, ‖K_h ⋆ λ̂_{h'} - λ̂_{h'}‖₂ - pen(h'))`, where `λ̂_{h'}` is the kernel estimate with
bandwidth `h'` and `pen` is the penalty: the positive part of the discrepancy between double
and single smoothing, minus the penalty (the value is `0` when `H` is empty).
