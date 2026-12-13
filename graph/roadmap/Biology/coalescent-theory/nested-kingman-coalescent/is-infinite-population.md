# Is Infinite Population

An **∞-population nested Kingman coalescent** with gene coalescence rate `c` (Lambert and
Schertzer 2020, Definition 5.2): a process `X t`, `t > 0`, on a measure space `(Ω, P)`, which
comes down from infinitely many species, each carrying at least one gene lineage. Definition 5.2
takes `P` to be a probability measure, and the statements that use this structure assume
`IsProbabilityMeasure P`: for `P = 0` every field below holds for any process with measurable
`X t`.

* (i) For every `t > 0`, conditionally on `X t`, the shifted process `(X (t + u))_{u ≥ 0}` is a
  nested Kingman coalescent started at `X t`: `X t` is a random variable (`measurable`), and for
  every state `x` and measurable set `B` of paths indexed by `u ≥ 0`, the probability that
  `X t = x` and the shifted path lies in `B` is `P(X t = x)` times the probability that the
  path of the chain started at `x` lies in `B` (`markov`; the states are countable, so this is
  the conditional law). Being a nested coalescent, the shifted process has càdlàg paths: almost
  surely the path is right-continuous with left limits at every `t > 0`, for the discrete
  topology of the states (`cadlag`), which the condition on the laws alone would not ensure.
* (ii) For every `t > 0`, almost surely every species of `X t` carries at least one gene
  lineage (`pos`).
* (iii) Almost surely the number of species tends to `∞` as `t ↓ 0` (`tendsto`).

The probability of the event about the chain started at `x` is read as the outer measure of
the set of steps whose path lies in `B`, so no measurability of the path map is needed. Values
of `X t` for `t ≤ 0` play no role.
