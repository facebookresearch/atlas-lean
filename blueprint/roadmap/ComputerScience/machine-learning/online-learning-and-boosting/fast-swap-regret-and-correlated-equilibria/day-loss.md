# Daily losses from rewards

The loss vector of day `t` under the
reward-to-loss convention `ℓ = B - r`: shifting all rewards of a meta-day by
the constant `B` preserves the multiplicative-weights distributions while
keeping every loss in `[0, B]`. Past the horizon the losses are zero (the
construction only queries days below it).
