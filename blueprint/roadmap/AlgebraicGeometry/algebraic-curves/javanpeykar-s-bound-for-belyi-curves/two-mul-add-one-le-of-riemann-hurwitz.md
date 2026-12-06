# The Riemann–Hurwitz count for a map ramified above three points

Let `ι` be a finite
type (the points of a curve `Y` above the three marked values `0`, `1`, `∞`), `b : ι → Fin 3` a
surjection (the marked value below each of them; it is surjective because every fibre is
nonempty), and `e : ι → ℕ` (the ramification indices), with `∑_{b y = t} e y = d` for each of the
three marked values `t`. If the Riemann–Hurwitz equation
`2 g - 2 = -2 d + ∑_y (e y - 1)` holds in `ℤ`, then `2 g + 1 ≤ d`.

The sum `∑_y (e y - 1)` is `3 d - n` with `n ≥ 3` the number of points above `0`, `1`, `∞`, so
`2 g - 2 ≤ d - 3`. No positivity of the `e y` is needed. Source: A. Javanpeykar, *Polynomial
bounds for Arakelov invariants of Belyi curves*, Algebra Number Theory 8 (2014), Lemma 3.2.2,
p. 106 ("g ≤ deg π ... the statement follows from the Riemann–Hurwitz formula").
