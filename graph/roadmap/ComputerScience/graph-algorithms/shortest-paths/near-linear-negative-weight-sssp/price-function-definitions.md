# Price Function Definitions

`PriceFunctionDefinitions` packages a reweighting operation, edge predicates (`nonnegativeEdge`,
`negativeEdge`, `neutralizes`), price predicates (`feasible`, `valid`) and two relations on
weights (`equivalent`, `weaklyEquivalent`). Its remaining fields specify the operation, its
composition law, the meanings of the predicates and relations, and positive scaling.

For the mathematical definitions see [Price functions and reduced weights](price-functions-and-reduced-weights.md).

Sources: Donald B. Johnson (JACM 1977); Bernstein, Nanongkai and Wulff-Nilsen (FOCS 2022,
arXiv:2203.03456); Bringmann, Cassis and Fischer (FOCS 2023, arXiv:2304.05279); Huang, Jin and
Quanrud (SODA 2025, arXiv:2407.04872).
