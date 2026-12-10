# The shifted Hill function of a regulatory link

The shifted Hill function with maximal
fold change `lam`,
threshold `x0` and Hill coefficient `n`:
`H^S(x) = lam + (1 - lam) / (1 + (x / x0) ^ n)`, for `x ≥ 0`.
With `lam > 1` the link is activating, with `0 ≤ lam < 1` it is inhibitory.
The formula is total: `x / x0` uses division by zero equal to zero, and `hill`
is `MathlibExt.Biology.Dynamics.ToggleSwitch.hill`.
