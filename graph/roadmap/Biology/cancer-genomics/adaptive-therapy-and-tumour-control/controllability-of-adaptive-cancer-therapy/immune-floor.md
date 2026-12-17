# Comparison function of the immune lower bound

`y(t) = (β / K) (1 - e^{-K t})`, the
comparison function in the proof of Theorem 2.7, which the source specifies by `y' = β - K y`
and `y(0) = 0`; Lean's division gives `y = 0` when `K = 0`.

## Sources

- J. Morgan, B. Q. Tang, H.-M. Yin, "Existence, Stability and Optimal Drug Dosage for a Reaction-Diffusion System Arising in a Cancer Treatment", arXiv:2408.02227v2 (2024), proof of Theorem 2.7.
