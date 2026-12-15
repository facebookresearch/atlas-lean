# Mass-effect regional coexistence in a two-patch metacommunity

When two competing species each competitively exclude the other in opposite isolated patches, weak positive symmetric dispersal $0 < d < d_{\max}$ persists a locally asymptotically stable four-component positive equilibrium in which both species occupy both patches simultaneously via spatial mass effects.

**Setting.** Consider two competing species $i \in \{1, 2\}$ across two habitat patches $k \in \{1, 2\}$ coupled by symmetric dispersal $d \ge 0$:

$$\dot{N}_{i,k} = N_{i,k} \bigl(r_{i,k} - a_{i1,k} N_{1,k} - a_{i2,k} N_{2,k}\bigr) + d\,(N_{i,3-k} - N_{i,k}) \qquad (i, k \in \{1, 2\}),$$

with positive local parameters $r_{i,k}, a_{ij,k} > 0$. Assume **opposite local competitive dominance** at $d = 0$: in patch $1$, species $1$ excludes species $2$ globally ($\hat{N}_{1,1} = r_{1,1} / a_{11,1} > 0$ with negative invader growth $g_{2,1} := r_{2,1} - a_{21,1} \hat{N}_{1,1} < 0$); in patch $2$, species $2$ excludes species $1$ globally ($\hat{N}_{2,2} = r_{2,2} / a_{22,2} > 0$ with negative invader growth $g_{1,2} := r_{1,2} - a_{12,2} \hat{N}_{2,2} < 0$).

**Theorem (Weak-dispersal mass-effect coexistence).** At $d = 0$, the decoupled four-dimensional equilibrium $E_0 = (\hat{N}_{1,1}, 0, 0, \hat{N}_{2,2})$ is hyperbolic and locally asymptotically stable with negative Jacobian eigenvalues $-r_{1,1}, g_{2,1}, g_{1,2}, -r_{2,2} < 0$. By the implicit function theorem, there exists $d_{\max} > 0$ and a unique $C^1$ equilibrium branch $E(d) = (N_{1,1}^*(d), N_{2,1}^*(d), N_{1,2}^*(d), N_{2,2}^*(d))$ for $d \in [0, d_{\max})$ such that $E(0) = E_0$, $E(d)$ is locally asymptotically stable, and for every $d \in (0, d_{\max})$ all four components are strictly positive with leading-order sink densities

$$N_{2,1}^*(d) = \frac{\hat{N}_{2,2}}{|g_{2,1}|}\, d + O(d^2) > 0, \qquad N_{1,2}^*(d) = \frac{\hat{N}_{1,1}}{|g_{1,2}|}\, d + O(d^2) > 0.$$

Thus weak dispersal converts regional niche partitioning into local coexistence in every patch despite negative local invasion growth rates.

## Depends on

- [Global outcomes of two-species Lotka–Volterra competition](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/competition-and-coexistence/two-species-lotka-volterra-competition-complete-global-outcome-classif.md)
- [Pulliam source–sink persistence threshold and equilibrium](pulliam-source-sink-patch-equilibrium.md)

## Proof depends on

- [Global outcomes of two-species Lotka–Volterra competition](../../../species-interactions-and-chemostats/lotka-volterra-predator-prey-model/competition-and-coexistence/two-species-lotka-volterra-competition-complete-global-outcome-classif.md)

## Sources

- P. Amarasekare and R. M. Nisbet, "Spatial Heterogeneity, Source–Sink Dynamics, and the Local Coexistence of Competing Species", *The American Naturalist* 158(6) (2001), 572–584 (two-patch source–sink competition and weak-dispersal coexistence). <https://doi.org/10.1086/323586>
