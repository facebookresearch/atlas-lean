# Feasible

A program `P` is feasible for problem (6) if it is `Admissible` and its rates satisfy
the resource constraints `VaccinationPriority.Feasible m.size A B P.rate`: for every `t ≥ 0`,
`∑ g, P.rate g t ≤ A(t)` (delivery capacity) and `∑ g, ∫₀ᵗ P.rate g ≤ B(t)` (available
supply). That structure also asks, in each group and for every `t ≥ 0`, for integrability on
`[0,t]`, `P.rate g t ≥ 0` and `∫₀ᵗ P.rate g ≤ size g`; `Admissible` already imposes the last
two, and integrability on all of `ℝ`.
