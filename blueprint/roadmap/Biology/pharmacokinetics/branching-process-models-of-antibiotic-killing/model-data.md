# Data of the two-type antibiotic-killing model with their defining conditions

Given a measure `P`, offspring pairs `offspring n i` (the live and dead cells produced by live
parent `i` of generation `n`; index `i = 0` is the first parent), an initial live count `x₀`, a
concentration `c`, numbers `p₀`, `p₁`, `p₂` and Hill parameters `α`, `β`, the data are: the
population `(Xₙ, Yₙ)` of live and dead cells, with `(X₀, Y₀) = (x₀, 0)`, `Xₙ₊₁` the sum of the
live coordinates of `offspring n i` over `i < Xₙ`, and `Yₙ₊₁` equal to `Yₙ` plus the sum of their
dead coordinates; the total count `Zₙ = Xₙ + Yₙ`; for every `n` and `i`, the events that
`offspring n i` equals `(0, 1)`, `(1, 0)` and `(2, 0)` have `P`-measure `p₀`, `p₁` and `p₂`; a
generating function `f` with `f(s) = p₀ + p₁ s + p₂ s²` and `f(s)` the integral against `P` of
`s` raised to the live coordinate, for `s ∈ [0, 1]`; the offspring mean `m = p₁ + 2 p₂`, which
lies in `[0, 2]`, with both coordinates integrable, live coordinates of mean `m` and dead
coordinates of mean `p₀`; the mean matrix `((m, p₀), (0, 1))`, whose first row is these two
means; a Hill response equal to `2 / (1 + α d ^ β)` at every concentration `d ≥ 0`, with
`0 ^ β = 0`, value `2` at `0`, values in `(0, 2)` for `d > 0`, strictly decreasing on `(0, ∞)`;
the minimal inhibitory concentration `α ^ (-(1 / β))`, the least `d ≥ 0` at which the response
is at most `1`; and, if `m` equals the response at `c`, every live coordinate has mean equal to
it.
