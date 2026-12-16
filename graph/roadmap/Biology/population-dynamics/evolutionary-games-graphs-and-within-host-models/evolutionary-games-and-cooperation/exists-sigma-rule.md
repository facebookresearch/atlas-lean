# Structure coefficient of a two-strategy game under weak selection

Let `Ω` be a finite set
of states, `x i` the frequency of strategy `A` in state `i`, and `ρ` a bijection of `Ω` with
`x (ρ i) = 1 - x i`. For payoffs `R, S, T, P` and selection intensity `w`, the transition matrix
is `Q (wR, wS, wT, wP)`, where `Q` maps `ℝ⁴` to the square matrices indexed by `Ω`. Assume that
`Q v` is row stochastic for `v` near `0`, that each entry of `Q` is differentiable at `0`, that
`Q (P, T, S, R) (ρ i) (ρ j) = Q (R, S, T, P) i j` for all reals `R, S, T, P` and states `i, j`,
that `Q 0` has exactly one stationary distribution, and that for every family `κ_w` of
stationary distributions of `Q (0, w, 0, 0)` near `w = 0`, every derivative of `κ_w ⬝ᵥ x` at
`w = 0` is nonnegative. Then there are reals `k` and `k' ≥ 0` such that:
1. for all `R, S, T, P` and every family `κ_w` of stationary distributions of
   `Q (wR, wS, wT, wP)` near `w = 0`, `w ↦ κ_w ⬝ᵥ x` has derivative `k (R - P) + k' (S - T)` at
   `w = 0`; if this derivative is positive, then `κ_w ⬝ᵥ x > 1/2` for all small `w > 0`, and if it
   is negative, then `κ_w ⬝ᵥ x < 1/2` for all small `w > 0`;
2. there is `σ ∈ ℝ` with `k (R - P) + k' (S - T) > 0 ↔ σ R + S > T + σ P` for all `R, S, T, P`,
   or `k (R - P) + k' (S - T) > 0 ↔ R > P` for all `R, S, T, P`, if and only if `k > 0` or
   `k' > 0`.

Tarnita et al. take the transition probabilities `P_ij(wa, wb, wc, wd)` infinitely
differentiable at `w = 0` and the chain primitive, call `A` favoured over `B` under weak
selection when `⟨x⟩` has a positive derivative at `w = 0`, and state that `A` is then favoured
if and only if `σ a + b > c + σ d` for some `σ ∈ ℝ ∪ {∞}` that does not depend on `a, b, c, d`,
where `σ = ∞` means `a > d`. Clause 2 limits this claim to the case `k > 0` or `k' > 0`.

## Sources

- C. E. Tarnita, H. Ohtsuki, T. Antal, F. Fu and M. A. Nowak, J. Theor. Biol. 259 (2009) 570–581, numbering of the PubMed Central author manuscript PMC2710410 (the version read): Section 2, the Theorem and Eq. (5), Section 3, Eqs. (6)–(16), and Appendix B.
