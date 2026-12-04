# Transition matrix of aspiration dynamics

For a payoff function `π` (`π s i` is the payoff
of individual `i` in the strategy profile `s : Fin N → Bool`), aspirations `e i`, decision
functions `g i : ℝ → ℝ` and a selection intensity `β`, write `p_i(s) = g_i(β (e_i - π s i))`, and
`switchAt s i` for the profile `s` with the strategy of `i` switched. The entry from `s` to `t` is
`∑ i, N⁻¹ * (p_i(s) [t = switchAt s i] + (1 - p_i(s)) [t = s])`, where `[t = u]` is `1` if
`t = u` and `0` otherwise. Read for `N ≥ 1` and decision functions with values in `[0, 1]`, it is
the update rule of the source: an individual `i` chosen uniformly at random switches strategy with
probability `p_i(s)`.

## Sources

- B. Wu and L. Zhou, PLoS Comput. Biol. 14(9) (2018), e1006035, Models section.
