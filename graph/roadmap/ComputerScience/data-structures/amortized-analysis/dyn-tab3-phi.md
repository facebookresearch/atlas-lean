# Dyn Tab3 Phi

The insert-and-delete dynamic-table potential, real-valued:
`dynTab3Phi (n, l) =
if 2 * (n : ℝ) < (l : ℝ) then (l : ℝ) / 2 - (n : ℝ)
else 2 * (n : ℝ) - (l : ℝ)`.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab3`.)
