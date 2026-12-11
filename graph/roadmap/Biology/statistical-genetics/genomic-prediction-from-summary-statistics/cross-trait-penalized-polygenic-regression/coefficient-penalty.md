# Coefficient Penalty

One coefficient's sparsity penalty with tuning parameter `lam1`: the Lasso penalty `lam1 *
|t|`, or the MCP with shape parameter `γ`, `lam1 * ∫ x in 0..|t|, max (1 - x / (γ * lam1))
0`. At `lam1 = 0` the MCP is zero; in its integrand Lean's convention `x / 0 = 0` applies.
