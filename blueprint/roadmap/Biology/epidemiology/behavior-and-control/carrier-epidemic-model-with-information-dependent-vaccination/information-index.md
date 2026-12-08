# Information index with exponentially fading memory

For a prevalence history
`I : ℝ → ℝ`, a memory rate `a` and an information `k` per infectious individual, the information
index at time `t` is

`M(t) = ∫_{-∞}^t k I(τ) a e^{-a (t - τ)} dτ`,

past prevalence weighted by the exponential memory kernel `s ↦ a e^{-a s}`. The integral is
Lebesgue's (`0` when the integrand is not integrable).

## Sources

- Buonomo, d'Onofrio, Kassa and Workineh, Math. Methods Appl. Sci. 45 (2022) 732–748, the index (4) with the information (8) and the kernel (9).
