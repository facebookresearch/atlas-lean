# Ex ante revenue

`sSup` in `ℝ` of the values `∑ i, R i (q i)` over ex ante feasible `q`
(program (3) of Alaei et al., author version, §2). The set is never empty, so when it is bounded
above this is its least upper bound; when it is not bounded above the value is `0` by the
convention for `sSup` in `ℝ`, not a supremum. `sum_le_exAnteRevenue` and `exAnteRevenue_mono`
therefore assume a bound above, which holds when each `R i` is bounded above on `[0, 1]`
(`bddAbove_exAnteValues`); `exAnteRevenue_le` needs none.
