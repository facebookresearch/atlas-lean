# The excess is at most `C* - 2`

**The excess is at most `C* - 2`.** Let `l` be a list of pairs `(v, q)` with `v > 1` and
`0 < q < 1`, in any order, and let `W`, `acc`, `P` be reals with `GapInv W acc P`, `P ≥ 0`,
`W ≥ 0` and `ConstraintsFrom W l`. Then `acc + P · excess l ≤ ∫_{(1, ∞)} (1 - e^{-Q})`, which is
`cStar - 2`. From the initial state `W = acc = 0`, `P = 1` this bounds `excess l`, the excess
formula of `l` in list order, not a revenue.

## Sources

- Y. Jin, P. Lu, Z. G. Tang and T. Xiao, "Tight revenue gaps among simple mechanisms", SODA 2019 and SIAM J. Comput. 49 (2020); arXiv:1804.00480v2, Section 3.2, the display after Lemma 4 (Lemma 4 for every index, then `∫_{vₙ}^∞ ≤ ∫_1^∞`).
