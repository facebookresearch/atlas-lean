# Omnipredictor with a supplied post-processing

For a supplied action map `k`, the
predictor `p` is an `ε`-omnipredictor for the losses `L` against the comparators `C` when
`ε ≥ 0` and, for every loss `ℓ ∈ L`, the losses of the selected actions `k ℓ ∘ p` and of every
comparator are integrable and the risk of `k ℓ ∘ p` is at most the extended-real infimum of the
comparator risks plus `ε`. The action map is an argument, not chosen here; no optimal
comparator, nonempty comparator class, or lower bound on comparator risks is presumed.

## Sources

- Gopalan et al., *Omnipredictors* (ITCS 2022), §4, Definition 3, which permits any loss-dependent post-processing. In Gopalan et al., *Loss Minimization through the Lens of Outcome Indistinguishability* (ITCS 2023), Definition 3.7, `k ℓ` is the Bernoulli-optimal decision function; here that optimality is the separate hypothesis `hkOptimal` of `bayes_isOmnipredictor`.
