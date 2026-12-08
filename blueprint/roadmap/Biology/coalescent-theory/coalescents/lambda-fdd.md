# The finite-dimensional distribution of the Λ-coalescent

**The finite-dimensional distribution of the Λ-coalescent** of a sample of `n` genes, started
from the partition into singletons `⊥` at time `0` and observed at the times
`t 0 ≤ t 1 ≤ ⋯ ≤ t k`: the probability of being at `x i` at time `t i` for every `i`. With
`P t = ctmcTransition (rateMatrix Λ n) t = exp (t • rateMatrix Λ n)` the transition function of
the chain, it is, by the Markov property, the time-`t 0` probability `P (t 0) ⊥ (x 0)` times the
transition probabilities `P (t (i + 1) - t i) (x i) (x (i + 1))` between consecutive
observations, as `CanningsKingman.kingmanFDD` is for Kingman's coalescent. At such times it is the
probability, under `inputMeasure Λ n`, that the path process started from `⊥` is at `x i` at
time `t i` for every `i` (`lambdaFDD_eq_inputMeasure_real`). The formula is defined for all real
times `t i`; this reading needs `0 ≤ t 0 ≤ ⋯ ≤ t k`.
