# Dyn Tab2 Phi

The generalised-growth table potential for real parameters `a`
and `c`, with no hypotheses on them in the definition:
`dynTab2Phi a c (n, l) =
a * (n : ℝ) - (1 / (c - 1)) * (l : ℝ)`, using Lean's real division.
(T. Nipkow, "Amortized Complexity", AFP 2014,
`Amortized_Examples.thy`, `Dyn_Tab2`.)
