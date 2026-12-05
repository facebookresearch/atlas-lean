# Rolling Cap

Post-action cap after `t` completed periods, used at decision `t + 1`. The test
`t ≤ j + m` selects periods `max(t - m + 1, 1)` through `t` without truncated-subtraction
errors. At the empty history the cap is one.
