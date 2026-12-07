# Infection-free dynamics

Let the parameters be admissible (`Admissible n P`), with `n ≥ 1`
and `p n = 0`; this includes the model without vaccination, `p = 0`. Write
`e_n = Pi.single (Fin.last n) 1` for the state of the stages with `S_n = 1` and `S_i = 0` for
`i < n`.

1. The only state with prevalence `0` at which `field n P` vanishes has stages `e_n`.
2. There are `C, α > 0` such that every forward solution `x` (`IsSolution n P x`) with
   `x 0 (.inl ()) = 0` keeps `x t (.inl ()) = 0` and satisfies
   `‖S(t) - e_n‖ ≤ C e^{-α t} ‖S(0) - e_n‖` for all `t ≥ 0`, where `S(t) = fun i => x t (.inr i)`
   (sup norm).

## Sources

- S. Elgart, *A perturbative approach to the analysis of many-compartment models characterized by the presence of waning immunity*, arXiv:2109.05605v2 (2021), Theorem 3.1 (with system (3.1)) and its proof in Appendix A.
