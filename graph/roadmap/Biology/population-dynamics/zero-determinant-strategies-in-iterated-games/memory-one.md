# Memory-one strategy in the iterated prisoner's dilemma

For `p = (p_CC, p_CD, p_DC, p_DD)`
with entries in `[0, 1]` (`IsStrategy p`) and `p₀ ∈ [0, 1]`, `memoryOne p p₀` is the strategy
that cooperates in round `0` with probability `p₀` and in round `t + 1` with probability `p a`,
where `a` is the outcome of round `t`, own action first.

## Sources

- C. Hilbe, A. Traulsen and K. Sigmund, Games and Economic Behavior 92 (2015), 41–52, Definition 1.
