# Healthy Extinction Probability

Healthy-population extinction probability for the jump-and-hold process with event kernel
`P` and event rate $x + (1 + \lambda) y$, started from `s₀`. The rate at `(0, 0)` is padded to `1`
for fictitious self-loops. Extinction is observed at integer times: zero healthy cells is
absorbing for the virus model, so for the non-explosive model with finite offspring means this
is the event $T_X < \infty$ where $T_X = \inf\{t \ge 0 : X(t) = 0\}$.
