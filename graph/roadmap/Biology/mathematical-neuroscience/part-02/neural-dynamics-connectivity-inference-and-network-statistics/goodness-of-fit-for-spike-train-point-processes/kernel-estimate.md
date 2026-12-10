# Kernel Estimate

Kernel estimate from the superposition of the `n` observations: `(1 / n) Σ_T K_h(x - T)`,
summed over all observed points `T` of the `n` processes, with `K_h(y) = K(y / h) / h`
(the value is `0` when `n = 0`).
