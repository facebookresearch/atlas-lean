# One buyer of the induction

Let `GapInv W acc P` hold with `P ≥ 0` and `W ≥ 0`, and let
`a = (v, q)` have `v > 1`, `0 < q < 1` and satisfy (C3.2) at this buyer: `W + wgt a ≤ Rgap v`.
Then `GapInv (W + wgt a) (acc + (v - 1) q P) (P (1 - q))`, always in the case with `y > 1`.

The accumulator grows by the excess `(v - 1) q P`; offering `v` earns `v q P`. The step compares
this one buyer with the buyer of the same weight at the tight value `y' = R⁻¹(W + wgt a)`, the
inequality behind the source's Lemma 3, and then applies the estimates of Lemma 4: from the
initial case the limits at `y → ∞` (`fact_two_top`, `fact_three_top`, `base_le_potential`),
otherwise Facts 2 and 3 between the old and the new tight value (`fact_two`, `fact_three`,
`step_le_potential`). It does not build the source's modified instance, and the source states
Lemma 4 for instances that make (C3.2) tight, its (C3.3).

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Lemma 3 (Appendix C.4) and Lemma 4 (Appendix C.5).
