# Cost

The total cost `∫ t in 0..T, (A * u t + β * S t * Yₙ t)`, the interval integral from `0` to
`T` of `runningCost` along the control `u` and the trajectory `x`, with `S t = x t 0` and
`Yₙ t = x t (Fin.last n)`. In `IsAdmissible`, `T` is the control's own extinction time.
