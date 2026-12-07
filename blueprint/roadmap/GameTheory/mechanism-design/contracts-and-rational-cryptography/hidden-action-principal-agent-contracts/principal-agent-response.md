# Hidden-action principal-agent instance and contract

**Principal-agent response selector.** There are `n + 1` actions and `m` outcomes. Action indices start at zero, with ordered costs and a zero-cost first action; outcome
rewards are nonnegative. The existing `Model.law` gives nonnegative outcome probabilities summing
to one. Expected reward is `M.payment M.reward a`, expected payment is `M.payment t.val a`, agent
utility is `M.agentUtility t.val a`, and principal utility is `M.profit t.val a`.

For every outcome-dependent nonnegative contract, the response selects an agent best response,
breaking ties in favour of the principal. It participates at outside utility zero, and its agent
utility is at least the first action's expected payment, which is nonnegative.

## Sources

- S. J. Grossman and O. D. Hart, *An Analysis of the Principal-Agent Problem*, Econometrica 51(1) (1983); P. Dütting, T. Roughgarden and I. Talgam-Cohen, *Simple versus Optimal Contracts*, EC 2019, §2, arXiv:1808.03713.
