# Channel wait cdf

For channel `e` with rate `h`, fixed counts, `τ ≤ t`, positive sizes and
nonnegative emigration fractions on `[τ,∞)`, assume `h` is integrable on each `[τ,s]` there.
The uniform probability of `wait h τ ≤ t - τ` is `∫ x in τ..t, h x * exp (-∫ y in τ..x, h y)`;
the finite-time distribution need not exhaust unit mass.
