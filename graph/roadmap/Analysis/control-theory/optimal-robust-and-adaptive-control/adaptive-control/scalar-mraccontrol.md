# Scalar MRACControl

The scalar model-reference adaptive feedback `u = -θhat * x - a_m * x + r`: given the
model rate `a_m`, the reference `r`, the plant state `x` and the parameter estimate `θhat`,
the input applied at time `t` is `-θhat t * x t - a_m * x t + r t`.
