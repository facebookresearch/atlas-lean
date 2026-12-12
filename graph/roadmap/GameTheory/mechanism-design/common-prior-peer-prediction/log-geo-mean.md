# Log Geo Mean

The population average log forecast of answer `k` (the log of the geometric mean forecast),
when a fraction `w t` of the population has type `t` and type `t` forecasts `Y t`:
`∑ t, w t * log (Y t k)`. It is the source's statistic when `w` gives the type frequencies and
every type `t` with `w t > 0` forecasts a strictly positive probability vector `Y t`. If
`Y t k = 0` for some `t` with `w t > 0`, the source's geometric mean of the forecasts of `k` is
`0`, while `Real.log 0 = 0` makes this sum a finite number that is not the source's statistic;
non-normalized forecasts likewise fall outside the source's domain.
