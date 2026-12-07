# Price

The Rochet price anchored at `a`: `sInf` of the costs of the finite paths from `a` to `v`,
each edge weighted by its gain. For a cyclically monotone `u` these costs are bounded below
(`SocialChoiceMonotonicity.pathCosts_bddBelow`), so this is their infimum (`isGLB_price`); no
path attaining it is required. Without cyclic monotonicity the costs can be unbounded below,
and `sInf` is then only a default value.
