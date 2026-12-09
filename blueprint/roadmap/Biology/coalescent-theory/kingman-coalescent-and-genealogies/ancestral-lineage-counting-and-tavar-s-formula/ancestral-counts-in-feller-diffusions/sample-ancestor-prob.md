# Sample ancestor probability conditional on survival

The measure value for exactly $j$ distinct real labels in $n$ independent draws
from a normalized finite family measure, averaged conditional on positive total
mass (survival). For a probability measure `P` and measurable `F`, the draws at outcome
$\omega$ have common law $F_\omega/F_\omega(\mathbb R)$ and the averaging measure is
`cond P {ω | 0 < (F ω).mass}`. Thus this is explicitly a conditional-survival sample
ancestor probability, with replacement, when survival has positive probability.

The event is $|\operatorname{range}(a)|=j$ for `a : Fin n → ℝ`, where `n` and `j`
are arbitrary natural numbers. The definition uses extended nonnegative measure values;
it assumes neither normalization of `P` nor measurability of `F` in its signature.
If the conditioning event has measure zero or infinity, `cond` gives the zero measure.
Normalizing a zero family measure
also gives the zero measure; for $n=0$, the empty product is the point mass on the empty
tuple and its label count is zero.
