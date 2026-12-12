# Clone-size intensity of the first generation

For an initial size `V₀`, a type-0 birth
rate `a₀` and death rate `d₀`, a type-1 mutation rate `u₁`, an increment density `g` on `[0, b]`
and a time `t`, `firstClusterIntensity V₀ a₀ d₀ u₁ b g t` is the measure on `ℕ` whose mass at `n`
is the positive part of
`u₁ V₀ ∫_0^t ∫_0^b e^{(a₀ - d₀) s} g(x) P(a₀ + x, d₀, t - s; n) dx ds`,
where `P(a, d, r; ·) = prob a d r` is Kendall's law at time `r` of a linear birth–death process
with birth rate `a` and death rate `d` started from one cell.

## Sources

- R. Durrett, J. Foo, K. Leder, J. Mayberry, F. Michor, Theor. Popul. Biol. 78 (2010); arXiv:1003.1927, Section 2; D. G. Kendall, Ann. Math. Statist. 19 (1948).
