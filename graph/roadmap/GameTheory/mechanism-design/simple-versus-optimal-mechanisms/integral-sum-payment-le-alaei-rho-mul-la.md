# Mechanism revenue is at most `ρ M`, formal interim hypotheses

Let finitely many bidders
have independent values with probability laws `ν i` on `[0, ∞)`, each regular (`IsRegular`, raw
curve concave on `(0, 1]`), and let the real `M` bound the expected receipt `∫ anonymousReceipt r
d(∏ ν)` at every price `r > 0`, with `alaeiRho = 1 + V(Q⁻¹(1))`, where `Q⁻¹(1) = alaeiThreshold` is
the unique `p > 1` with `alaeiQ p = 1`. Let a mechanism have nonnegative allocations `p t i`,
measurable in the profile `t`, with `∑ i, p t i ≤ 1` at every profile, and payments `x t i` that are
integrable under `∏ ν` as functions of the whole profile. For each bidder `i`, let `interimAlloc`
and `interimPayment` be the Bochner integrals over the other bidders' values, at each report. Assume
that they are incentive compatible at every nonnegative true type against every nonnegative report
(`IsIncentiveCompatibleOn … 0 b` for every `b`), and that the truthful interim utility at type `0`
is nonnegative. Then `∫ ∑ i, x t i d(∏ ν) ≤ alaeiRho * M`.

The source takes allocations in `[0, 1]`; nonnegativity and feasibility force `p t i ≤ 1`, which is
derived here.

The Bochner integral is `0` at a report whose slice is not integrable, and joint integrability of
the payments does not make every slice integrable. So these hypotheses are formal conditions on the
totalized interim rules; they are not derived here from Bayesian incentive compatibility stated
almost everywhere. `integral_sum_payment_le_alaeiRho_mul_law_of_slices` adds integrable report
slices, under which the interim rules are the ordinary expectations. The bound holds for each
mechanism satisfying the hypotheses; no optimal mechanism is asserted to exist. The proof goes
through the ex ante revenue (`integral_sum_payment_le_exAnteRevenue_raw`).

## Sources

- S. Alaei, J. Hartline, R. Niazadeh, E. Pountourakis, Y. Yuan, Optimal auctions vs. anonymous pricing, arXiv:1507.02615v1, §2 (p. 4: the ex ante relaxation bounds the revenue of the optimal auction) and Theorem 1.1 (p. 2, upper bound).
