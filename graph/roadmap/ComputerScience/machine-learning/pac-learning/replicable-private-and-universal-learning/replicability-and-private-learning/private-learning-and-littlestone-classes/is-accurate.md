# Is Accurate

A randomized learner on `n` examples is `(α, β)`-accurate for the class `H` over a family of
probability distributions, where `0 < α < 1` and `0 < β < 1`, if for every distribution `D` in the
family the event that its released classifier has error at most the optimal error of `H` under `D`
plus `α` is measurable in the coins and the sample and has probability at least `1 - β` under the
product of the coin law and `n` independent draws from `D`. For realizable distributions the
threshold is simply `α`.
