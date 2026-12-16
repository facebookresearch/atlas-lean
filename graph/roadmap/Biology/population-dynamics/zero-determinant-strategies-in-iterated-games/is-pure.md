# Pure strategy in the iterated prisoner's dilemma

A behaviour strategy `σ`
(`IteratedGameMeanDistribution.Strategy`) is pure when, for every round `t` and every history `h`
of the outcomes of the earlier rounds, its probability of cooperating `σ.coop t h` is `0` or `1`.

## Sources

- J. García and M. van Veelen, Frontiers in Robotics and AI 5 (2018) 102, Section 3.1 (a pure strategy is a map from histories to actions).
