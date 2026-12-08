# First Order Intensity

The planar Gaussian density with mean `a` and variance `2σ²t` per axis
(`planarGaussianDensity a (2 * Real.toNNReal (σ ^ 2 * t))`), evaluated at the origin, times
`(∫⁻ x, ν t x).toReal`, the total mass of the local coalescence kernel at time `t` (`0` when
infinite). For `t ≤ 0` the variance is `0` and the value is `0`. This freezes the separation
density at the origin on the kernel, without discounting earlier coalescence.
