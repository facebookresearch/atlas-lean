# Shared Position

One-based position of the `i`-th shared spacer of `s` in `t`, with position zero
for `i = 0`. Equality of labels defines sharing. `Nat.nth`'s fallback only affects
outcomes without enough shared spacers, a null event in the stated model.
