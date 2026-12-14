# Establishment and rescue of a doomed lineage

Let `Z` be Feller's branching diffusion with
growth rate `m` started at `1` (`IsFellerProcess`), `Λ ≥ 0`, and `E` an exponential variable of
rate `1` independent of `Z`; the lineage produces a rescue genotype when `E ≤ Λ ∫₀^∞ Z_t dt`.
Then the probability that `Z` never hits `0` is `p_est(m)` (`establishmentProb`), the paths that
hit `0` have a finite integral, and the probability that the lineage hits `0` and produces a
rescue genotype is the probability that it hits `0` times `p(m, Λ)` (`rescueProb`).

## Sources

- Osmond, Otto and Martin (2020), Eqs. 3 and 4, which they take from Martin et al. (2013, equation S1.5; cf. Iwasa et al. 2004a, equation A.3) and from the diffusion approximation of the demography; the statement here is the exact form for the diffusion behind their approximations.
