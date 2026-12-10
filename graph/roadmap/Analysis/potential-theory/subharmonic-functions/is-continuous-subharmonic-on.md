# Is Continuous Subharmonic On

A function `u : ℂ → ℝ` is *continuous subharmonic* on `s` if `s` is open, `u` is continuous on
`s`, and `u` lies below every harmonic majorant on discs: whenever `0 < R`,
`closedBall c R ⊆ s`, and `h` is harmonic on `ball c R`, continuous on `closedBall c R` and at
least `u` on `sphere c R`, then `u ≤ h` on `ball c R`.

This is the continuous version of subharmonicity; general subharmonic functions are only upper
semicontinuous. `Complex.IsContinuousSubharmonicOn.le_circleAverage` gives the sub-mean-value
inequality on circles.
