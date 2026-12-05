# Myerson payment of a step allocation curve

If the allocation curve `Q` agrees,
almost everywhere on `(0, b]` and at `b` itself, with the constant `c` plus a jump of size
`h k` at each breakpoint `z k ≥ 0`, counted from the breakpoint on, then at every bid `b ≥ 0`
the Myerson payment `myersonPayment Q b = b * Q b - ∫₀ᵇ Q` is the sum of `z k * h k` over the
breakpoints `z k ≤ b` (Roughgarden 2013, Lecture 3, formula (6)). The values of `Q` at
breakpoints below `b` are unconstrained, so a curve that loses ties, taking the lower value
at a breakpoint, is covered.
