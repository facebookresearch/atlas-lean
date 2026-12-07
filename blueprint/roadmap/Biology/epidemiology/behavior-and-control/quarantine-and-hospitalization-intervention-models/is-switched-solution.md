# Solutions of the switched day–night model

Given times `t k` and values `a k`, the switch
takes the value `a k` on the interval `[t k, t (k + 1)]`. A curve `x` solves the switched model if
on each such interval it is an integral curve (`IsIntegralCurveOn`) of the field `field p (a k)`:
it solves the system `x' = field p (a k) x`, with derivatives within the interval, one-sided at
its ends. When `t k < t (k + 1) < t (k + 2)`, the derivative at `t (k + 1)` within the first of
these intervals is a left derivative, given by the value `a k`, and within the second a right
derivative, given by `a (k + 1)`: the value of the switch at the instant `t (k + 1)` plays no
role. The source's day–night switch, `1` at night and `0` by day, takes values `a k ∈ {0, 1}`.

## Sources

- M. S. Aronna and L. M. Moschen, Infect. Dis. Model. 9 (2024) 1198–1222, model (1) and the proof of Proposition B.1, with `α` constant on intervals.
