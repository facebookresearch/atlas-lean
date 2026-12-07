# Path integral

In the strategic game `G`, sum the deviator's payoff at the end
of each step minus their payoff at its start. The empty sum is zero for a path of zero
steps (Monderer–Shapley, §2, p. 130, with the payoff vector of `G`). If
`G.payoff i s = -c i s` for all `i` and `s`, then by
`UnilateralPath.neg_pathIntegral_eq_sum_cost_of_payoff_eq_neg_cost` the signed cost sum with the
same end-minus-start convention is `-γ.pathIntegral G`.
