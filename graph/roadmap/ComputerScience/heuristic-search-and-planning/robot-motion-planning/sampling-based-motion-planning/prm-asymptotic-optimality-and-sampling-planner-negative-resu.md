# PRM* asymptotic optimality and sampling-planner negative results (Karaman-Frazzoli)

This node collects the asymptotic-optimality and completeness results of Karaman and Frazzoli for sampling-based
planners with i.i.d. uniform samples in the configuration space $(0, 1)^d$, $d \ge 2$, for robustly feasible and robustly
optimal problems.

## Expansion

1. **PRM\* (Theorem 34).** The existing pages give the roadmap output and best cost. The optimality theorem at $r_n=\gamma_{\mathrm{PRM}}(\log n/n)^{1/d}$ with $\gamma_{\mathrm{PRM}}>2(1+1/d)^{1/d}(\mu(X_{\mathrm{free}})/\zeta_d)^{1/d}$ still requires positive-clearance path approximation, the chain of balls admitting collision-free roadmap connections, eventual occupancy almost surely, and bounded-variation convergence with transfer to cost. Here $\mu$ is Lebesgue measure and $\zeta_d$ is the volume of the Euclidean unit ball.
2. **Fixed-neighbor sPRM.** The tile occupancy calculation is separate from the argument excluding convergence to optimal cost for each fixed integer $k\ge 1$ with a Poisson sample count of mean $n$ (Theorem 31). The 1-nearest incompleteness result (Theorem 17) separately requires control of the component containing the start in a robustly feasible counterexample.
3. **Variable-radius sPRM.** The empty-ball expectation at $r(n)=\gamma n^{-1/d}$ does not give either planner result on its own. Theorem 20 requires a subcritical component argument showing failure of probabilistic completeness for some $\gamma>0$. Theorem 32 requires an obstruction to convergence in cost for every $\gamma\ge 0$, including the zero-radius case.
4. **Standard PRM and RRT.** Nested roadmaps give a limit of the best cost, not strict suboptimality. The nonoptimality of standard PRM (Theorem 29) still requires its reduction to RRT in the obstacle-free counterexample. Theorem 33 still requires the RRT branch argument that rules out convergence to the optimum.
5. **Original and repaired RRT\* radii.** The tree-update definition specifies the algorithm with the original $1/d$ exponent; it gives no optimality guarantee. Record the gap identified by Solovey, Janson, Schmerling, Frazzoli and Pavone in the proof of Theorem 38 without presenting the original exponent as settled. The proposed fixed-stretch bound with exponent $1/(d+1)$, still requiring a measurable terminal connection rule, is tracked on the separate [repaired-radius page](rrt-star-fixed-stretch-optimality.md).

**Statement prerequisites.** Reuse the Karaman–Frazzoli asymptotic-optimality predicate and the linked goal-region, [robust-feasibility](../robust-feasibility/robustly-feasible.md) and robust-optimality material. The precise probabilistic-completeness clauses still need separate coverage. For sample-sequence algorithms, reuse the PRM\* output and the radius-based RRT\* update with its specified steering rule. The standard PRM and RRT constructions, the steering rule for their concrete instantiations where applicable, and the fixed-neighbor and variable-radius sPRM variants still require precise definitions.

## Related topics

- [Fixed-stretch optimality of RRT* with the repaired radius](rrt-star-fixed-stretch-optimality.md)

## Depends on

- [Goal regions, robust optimality and asymptotic optimality for sampling planners](remaining-clauses-of-robust-feasibility-probabilistic-comple.md)
- [Robustly Feasible](../robust-feasibility/robustly-feasible.md)
- [Is Robustly Optimal](../optimality/is-robustly-optimal.md)
- [KFAsymptotically Optimal](../optimality/kfasymptotically-optimal.md)
- [Prm Star Output](../robust-feasibility/prm-star-output.md)
- [Prm Star Best Cost](../optimality/prm-star-best-cost.md)
- [The radius-based RRT* tree update](rrt-star-sample-sequence.md)

## Proof depends on

- [Best-cost convergence for nested roadmaps](nested-roadmap-cost-limit.md)
- [Occupancy probability for a Poisson roadmap tile](poisson-tile-occupancy.md)
- [Expected number of empty balls at the inverse-power radius](empty-balls-at-inverse-power-radius.md)

## Sources

- Sampling-based Algorithms for Optimal Motion Planning — S. Karaman, E. Frazzoli, Sec. 2.1 (configuration space $(0, 1)^d$, $d \ge 2$); Sec. 4.1, Theorems 17 and 20; Sec. 4.2, Definition 24, Theorems 29, 31–34 and 38; Appendix C (proof of Theorem 34). <https://people.eecs.berkeley.edu/~pabbeel/cs287-fa15/optreadings/rrtstar.pdf>
- Revisiting the Asymptotic Optimality of RRT* — K. Solovey, L. Janson, E. Schmerling, E. Frazzoli, M. Pavone, ICRA 2020, Abstract and Sec. III: gap in KF RRT* proof. <https://par.nsf.gov/servlets/purl/10192531>
