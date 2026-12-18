# Entire Hayman Admissibility

An entire function `G` is Hayman admissible at infinite radius if it is positive real
for every real radius `r > R₀` for some `R₀ > 0`, there is a real cutoff `δ(r) ∈ (0, π)` on
that interval, and the three Hayman conditions hold as `r → +∞`. The auxiliary functions
`a = haymanAuxiliaryA G` and `b = haymanAuxiliaryB G` both tend to `+∞`. The ratio of
`G (r * exp (I * θ))` to `G r * exp (I * θ * a r - θ ^ 2 * b r / 2)` tends uniformly to
one on `|θ| ≤ δ r`. The real quantity `sqrt (b r) * ‖G (r * exp (I * θ))‖ / (G r).re`
tends uniformly to zero on `δ r ≤ |θ| < π`, where `b r` is eventually positive by capture.
Each uniform estimate uses one radius threshold for all angles in its indicated arc.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, Cambridge University Press, 2009, §VIII.5.1, equations (47)–(48), p. 564, and Definition VIII.1, p. 565, at infinite radius, https://algo.inria.fr/flajolet/Publications/book.pdf.
