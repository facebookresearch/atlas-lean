# Charged fold

`fold step r xs` applies `step` to the solver state and each entry of `xs`
in order, starting from `r`; each entry adds `1` plus the charge that `step` returns.
