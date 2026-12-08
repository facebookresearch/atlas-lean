# The potential

`Φ(y) = (y - 1)(1 - e^{-Q(y)}) + ∫_{(y, ∞)} (1 - e^{-Q(t)}) dt`, a total
function of `y`. For `y > 1` it is the integration-by-parts form of the source's
`∫_y^∞ (t - 1) d(e^{-Q(t)})`; that identity with the Stieltjes integral is not proved here.

For the spectral instance with lowest price `vₙ > 1`, the virtual welfare `W` has distribution
function `e^{-Q(t)}` for `t ≥ vₙ`, with the remaining mass `e^{-Q(vₙ)}` at `W = 1`. For
`y ≥ vₙ`, `Φ(y)` represents `E[(W - 1) 1{W > y}]`, and `Φ(vₙ)` represents `E[(W - 1)₊]`.
For `1 ≤ y < vₙ`, both the CDF and this truncated expectation are constant, unlike their
analytic continuations on `(1, vₙ)`. If the lowest price is `1`, the endpoint CDF is given by
the right limit `0` of `e^{-Q(t)}`, not by evaluating the total real expression at `1`.

At `y = 1` the factor `y - 1` vanishes, so `Φ(1) = ∫_{(1, ∞)} (1 - e^{-Q}) = C* - 2` whatever the
value of the total function `Q` at `1`. This is the full integral of the source's final upper
bound, which writes it as `∫_1^∞ (x - 1)(-Q'(x)) e^{-Q(x)} dx`; that form has no boundary term
at `1` in the limit, since `0 ≤ (x - 1)(1 - e^{-Q(x)}) ≤ x - 1` for `x > 1`. It is not the
spectral expectation of an instance with `vₙ > 1`.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", arXiv:1804.00480v2, Section 3.2 (the spectral instance after Lemma 4, and the final upper bound).
