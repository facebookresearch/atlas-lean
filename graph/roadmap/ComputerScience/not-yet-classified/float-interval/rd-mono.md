# Round-down is monotone when the lower input is in range

Under valid format bounds (`1 ≤ p`, `qmin ≤ qmax`), if `|x| ≤ maxFloat p qmax` and `x ≤ y` (with `y` an arbitrary rational), then `rd x ≤ rd y`.
