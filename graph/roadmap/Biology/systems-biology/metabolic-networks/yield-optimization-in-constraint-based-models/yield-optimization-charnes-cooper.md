# Yield Optimization charnes Cooper

Yield maximization over a nonempty flux polyhedron is equivalent to the Charnes–Cooper
linear program: feasibility, unboundedness above and supremal objective values agree.
The forward normalization and its inverse for `t > 0` preserve feasibility and objectives.
Feasible points with `t = 0` are normalized recession directions; their objectives are limits
of yields along feasible rays. If an LP optimizer exists and every LP optimizer has `t = 0`,
the optimal yield is approached but is not attained at any finite flux.

Suprema are taken in `EReal`, with infeasibility represented by `⊥` and unboundedness by `⊤`.
The optimizer premise makes the final refinement nonvacuous.

## Sources

- S. Klamt, S. Müller, G. Regensburger and J. Zanghellini, "A mathematical framework for yield (vs. rate) optimization in constraint-based modeling and applications in metabolic engineering", Metabolic Engineering (2018), Equations (3)–(4), (7)–(15), Section 2.2.2, https://doi.org/10.1016/j.ymben.2018.02.001; A. Charnes and W. W. Cooper, "Programming with linear fractional functionals", Naval Research Logistics Quarterly 9 (1962), 181–186, https://doi.org/10.1002/nav.3800090303.
