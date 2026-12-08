# Has sample at depth

Detect a sample within a generation cutoff, starting with
vertex `a` at time `t` before the present. Depth `0` is `false`. At depth `d + 1`,
with `rate = birthRate + μ + ψ`, the lifetime is `-Real.log u (a, 0) / rate`, that is
`−log u(a,0)/(birthRate+μ+ψ)`. If `t < lifetime`, the present-sampling test
`u (a, 2) < ρ` decides (`true` iff the inequality holds). Otherwise the event type is
read from `u (a, 1)`: birth if `u (a, 1) < birthRate / rate`, death if
`u (a, 1) < (birthRate + μ) / rate`, else a sampling event. Birth returns the
disjunction (`||`) of the daughters `2 * a + 1` and `2 * a + 2` at depth `d` and time
`t - lifetime`; death returns `false`; a sampling event returns `true`, whatever the
removal outcome. Logarithms and division are totalized on null endpoint noise and
outside admissible parameters.
