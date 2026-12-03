# Regret in loss form

**Regret in loss form** (Lattimore and Szepesvári, Section 11.2). Fix `k ≥ 1` arms, a horizon
`n`, a loss table `y = (y_{t,i})` fixed in advance by the adversary and a policy `π` that plays on
`y` and observes the loss `y_{t,A_t}` of the arm it chooses. The regret of `π` in loss form is
`𝔼[∑_t y_{t,A_t}] - min_i ∑_t y_{t,i}`, where `(A_1, …, A_n)` has the action law of `π` on `y`
(`actionLaw π y`) and the expectation is the expectation under that probability mass function
(`PMF.expect`). Rounds and arms are counted from `0`: the source's `y_{t,i}` is
`y (t - 1) (i - 1)`.
