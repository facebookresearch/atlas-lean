# Anticipated regret

An agent choosing a menu today and a lottery from it tomorrow may dislike larger menus because she anticipates regret: after her tastes are realized she compares her choice with the best option that was available. Over menus of lotteries on a finite set of prizes, preferences satisfying weak order, strong continuity (von Neumann–Morgenstern continuity together with a Lipschitz condition in the Hausdorff metric), independence and dominance, which says that adding an option no better under commitment never helps, are exactly those represented by the expected utility of the chosen lottery minus a constant multiple of expected regret.

## Idea

For a probability measure $\mu$ over normalized expected utilities $u$ and a constant $K \ge 0$, the value of a menu $A$ is $\max_{p \in A} \int [u(p) - K(\max_{q \in A} u(q) - u(p))]\, d\mu$, which equals $(1+K)$ times the commitment value of the chosen lottery minus $K$ times the value of flexibility. The negative flexibility term makes additions to a menu weakly harmful, the opposite of preference for flexibility.

## Statements

- [Characterization of regret representations](regret-representation-theorem.md)
- [Support functions of menus](support-functions-of-menus.md)
- [Differences of support functions are dense](differences-of-support-functions-are-dense.md)
- [Under continuity, dominance is equivalent to strong dominance](dominance-iff-strong-dominance-under-continuity.md)
- [A menu preference has a Lipschitz affine representation on support functions](support-function-representation-of-menu-preferences.md)
- [A Lipschitz linear functional on support functions extends uniquely to all continuous functions](lipschitz-linear-functionals-on-support-functions-extend-uniquely.md)
- [Strong continuity with weak order and independence implies Hausdorff continuity](strong-continuity-implies-hausdorff-continuity.md)
- [The regret scale pins down the regret coefficient](regret-scale-pins-the-regret-coefficient.md)
- [Nontrivial regret forces the commitment utility to have norm below one](nontrivial-regret-forces-commitment-utility-norm-below-one.md)
- [Integrals of support functions determine a measure](support-function-integrals-determine-the-measure.md)
- [Ordinally equivalent affine functionals are positive affine transforms](ordinally-equivalent-affine-functionals.md)
- [Regret preferences satisfy dominance](regret-preferences-satisfy-dominance.md)
- [Singleton nontriviality holds exactly when the commitment utility is nonzero](singleton-nontriviality-iff-nonzero-commitment-utility.md)
- [Regret preferences satisfy positive set betweenness](regret-preferences-satisfy-positive-set-betweenness.md)
- [Additive expected-utility representation of menu preferences](additive-eu-representation-of-menu-preferences.md)
- [Every regret representation is an additive expected-utility representation](regret-representation-is-additive-eu.md)
- [A regret preference identifies commitment utility and regret up to a common scale](regret-representation-identifies-commitment-utility-and-regret.md)
- [Uniqueness of the parameters of a regret representation](uniqueness-of-regret-representation-parameters.md)
- [More regret prone if and only if the subjective state supports are nested](more-regret-prone-iff-support-inclusion.md)
- [More regret averse if and only if regret is larger at a common scale](more-regret-averse-iff-scaled-regret-dominates.md)
- [Regret vanishes exactly under monotonicity](regret-is-trivial-iff-monotonicity.md)
- [Multiple-temptation self-control and state-dependent regret are the same preferences](positive-set-betweenness-is-state-dependent-regret.md)

## Sources

- T. Sarver, "Anticipating regret: why fewer options may be better", *Econometrica* 76(2) (2008), 263–305, <https://doi.org/10.1111/j.1468-0262.2008.00834.x>. (not read; unverified)
