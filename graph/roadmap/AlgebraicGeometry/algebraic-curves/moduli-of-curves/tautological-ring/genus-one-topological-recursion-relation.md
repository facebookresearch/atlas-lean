# Genus-$1$ topological recursion relation for $\psi_1$

For every $n \ge 1$, the cotangent line class $\psi_1$ on $\overline{\mathcal{M}}_{1,n}$ equals $\frac{1}{12}\delta_{\mathrm{irr}}$ plus the sum of all separating boundary divisors isolating marking $1$ on a genus-$0$ component.

Specifically, pulling back the identity $\psi_1 = \lambda_1 = \frac{1}{12}\delta_{\mathrm{irr}}$ from $\overline{\mathcal{M}}_{1,1}$ along the iterated forgetful morphism $\overline{\mathcal{M}}_{1,n} \to \overline{\mathcal{M}}_{1,1}$ and tracking the comparison divisors $D_{1,k}$ at each step yields the **genus-$1$ topological recursion relation** in $A^1(\overline{\mathcal{M}}_{1,n}, \mathbb{Q})$:

$$\psi_1 = \frac{1}{12} \delta_{\mathrm{irr}} + \sum_{\substack{S \subseteq \{1, \dots, n\} \\ 1 \in S,\; |S| \ge 2}} [D_{0,S}],$$

where $D_{0,S}$ denotes the separating boundary divisor whose genus-$0$ component carries the markings in $S$ and whose genus-$1$ component carries $S^c$. In particular, for any $n \ge 1$, $\psi_1$ is expressed purely as a linear combination of boundary divisors, reducing every genus-$1$ descendant integral with $d_1 \ge 1$ to genus-$0$ integrals and lower-marking genus-$1$ integrals.

## Depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Normal-crossings boundary divisor and dual-graph stratification](../stable-curves-and-deligne-mumford/normal-crossings-boundary-stratification.md)

## Proof depends on

- [Cotangent line $\psi$-classes on $\overline{\mathcal{M}}_{g,n}$](psi-classes-on-mbar-gn.md)
- [Normal-crossings boundary divisor and dual-graph stratification](../stable-curves-and-deligne-mumford/normal-crossings-boundary-stratification.md)
- [Rational Picard group of $\overline{\mathcal{M}}_{g,n}$ and Mumford's divisor relation](picard-group-and-mumford-divisor-relation.md)
- [Comparison of $\psi$-classes under the forgetful morphism](psi-class-pullback-comparison-lemma.md)
- [Structure and generic $\mathbb{Z}/2$ stabilizer of $\overline{\mathcal{M}}_{1,1}$](../stable-curves-and-deligne-mumford/genus-one-moduli-stack-mbar-1-1.md)

## Sources

- E. Witten, *Two-dimensional gravity and intersection theory on moduli space*, Surveys in Differential Geometry 1 (1991), §2, pp. 253–254, [https://doi.org/10.4310/SDG.1990.v1.n1.a5](https://doi.org/10.4310/SDG.1990.v1.n1.a5).
- E. Arbarello and M. Cornalba, *Combinatorial and algebro-geometric cohomology classes on the moduli spaces of curves*, J. Algebraic Geom. 5 (1996), §2, p. 715.
- D. Zvonkine, *An introduction to moduli spaces of curves and their intersection theory*, EMS, 2012, §2.3, Proposition 2.6, pp. 687–689, [https://doi.org/10.4171/103-1/12](https://doi.org/10.4171/103-1/12).
