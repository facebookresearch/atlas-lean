# Evolutionary stability of cooperative action rules under indirect reciprocity

Let
`b, c, α, β > 0`, let `0 < μ ≤ 1/2` be the probability of a reputation error and `q = 1 - 2μ` the
social resolution, and write `CD`, `CP` and `DD` for the action rules that cooperate with good
recipients and defect against bad ones, cooperate with good recipients and punish bad ones, and
always defect. An action rule `s` is evolutionarily stable under a social norm `n` when it is so
in the symmetric game whose payoff of `t` against `s` is `invasionPayoff b c α β μ n t s`
(`EvolutionaryGame.IsEvolutionarilyStable`). Call `n` a `CD` norm when it gives a good
reputation for cooperating with a good recipient and for defecting against a bad one, and a bad
reputation for defecting against a good one and, when `α ≤ c`, for punishing a good one; call it
a `CP` norm when it gives a good reputation for cooperating with a good recipient and for
punishing a bad one, and a bad reputation for defecting against either, for punishing a good
recipient when `α ≤ c` and for cooperating with a bad one when `c ≤ α`. Then:

1. every action rule that cooperates with good recipients and is evolutionarily stable under some
   norm is `CD` or `CP`; and an action rule that cooperates with good recipients is stabilized
   (`Stabilizes`) by some norm, for some parameters `b', c', α', β' > 0` and `0 < μ' ≤ 1/2`,
   if and only if it is `CD` or `CP`;
2. under a `CD` norm, `CD` is evolutionarily stable if and only if `q > c/b`;
3. under a `CP` norm, `CP` is evolutionarily stable if and only if `q > max {c, α}/(b + β)`;
4. `DD` is evolutionarily stable under every norm;
5. if `max {c, α}/(b + β) < q < c/b`, then `CD` is evolutionarily stable under no norm, and every
   `CP` norm stabilizes `CP`;
6. some error rate `μ'` with `0 < μ' ≤ 1/2` satisfies `max {c, α}/(b + β) < 1 - 2μ' < c/b`
   if and only if `α/(b + β) < c/b` and `max {c, α} < b + β`; the second condition
   follows from the first when `c ≤ b`; and under both, the set of error rates `μ'` with
   `0 < μ' ≤ 1/2` at which some norm stabilizes `CD` is a proper subset of the set of those at
   which some norm stabilizes `CP`;
7. a norm stabilizes `CD` if and only if it is a `CD` norm and `q > c/b`, and it stabilizes `CP`
   if and only if it is a `CP` norm and `q > max {c, α}/(b + β)`;
8. a norm that stabilizes an action rule that cooperates with good recipients gives a good
   reputation for following the rule against a recipient of either reputation, and a bad one for
   every action that costs less than the action the rule prescribes against that recipient.

## Sources

- H. Ohtsuki, Y. Iwasa and M. A. Nowak, Nature 457 (2009), 79–82, main text and Fig. 2, and Supplementary Information, Sections 2 and 3, for the model with `0 < μ < 1/2`, the norms that stabilize `CD` and `CP` when `α < c` and when `α > c`, the thresholds `q > c/b` and `q > max {c, α}/(b + β)` (the limits `ω → 1` of `ωqb > (2 - ω)c` and `ωq(b + β) > (2 - ω) max {c, α}`), the stability of `DD`, the instability of unconditional cooperation, the general pattern of item 8, and the stabilization of cooperation by punishment for some `q < c/b`. The source treats neither `α = c` nor the condition for the window of item 6 to hold admissible values of `q`.
