# Extinction Probability

Infected-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate `x + (1 + lambda) y`, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero infected cells is
absorbing, so this is equivalent to `Y(t) → 0` for the non-explosive virus model with finite
offspring means.
