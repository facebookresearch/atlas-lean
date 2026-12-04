# Action Fundamental Group

The **fundamental group of the action** of `G` on `X` at `x`: pairs `(g, [α])` of
`g : G` and a homotopy class of paths in `X` from `x` to `g • x`. The group structure is
`(g, [α]) * (h, [β]) = (g * h, [α · g β])` (`ActionFundamentalGroup.instGroup`).
