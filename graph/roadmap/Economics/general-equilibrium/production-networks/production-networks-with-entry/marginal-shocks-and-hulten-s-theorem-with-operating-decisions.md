# Marginal shocks and Hulten's theorem with operating decisions

In the [production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md), let $C^*(z)$ be GDP in the efficient allocation as a function of the productivity vector $z \in \mathbb{R}^n_{>0}$.

**Theorem.** For almost every $z$, $C^*$ is differentiable at $z$ and

$$\frac{\partial\log C^*}{\partial\log z_j}(z) = \frac{\lambda_jy_j}{C^*(z)},$$

where $\lambda_j$ and $y_j$ are the shadow price and output of good $j$ in the efficient allocation at $z$, with labor as numeraire scaled so that $C^*$ is measured in final goods.

## Depends on

- [Production network with entry and its efficient allocation](production-network-with-entry-and-efficient-allocation.md)
- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)

## Proof depends on

- [Efficient allocation with a fixed operating set](efficient-allocation-with-a-fixed-operating-set.md)
- [Flexible networks amplify gains and mitigate losses](flexible-networks-amplify-gains-and-mitigate-losses.md)
- [Hulten's theorem](../beyond-hulten-s-theorem/hulten-s-theorem.md)

## Proof sketch

A proof must:

- show that each $C(\theta, \cdot)$ is smooth in $z$ for fixed $\theta$, with $\partial\log C/\partial\log z_j = \lambda_jy_j/C$ by [Hulten's theorem](../beyond-hulten-s-theorem/hulten-s-theorem.md) applied to the efficient allocation with $\theta$ fixed;
- show that the set of $z$ at which two operating sets tie for the maximum and the maximizer switches has Lebesgue measure zero. For instance, show that $C(\theta, \cdot) - C(\theta', \cdot)$ is real analytic and not identically zero on the relevant region, or use that a maximum of finitely many smooth functions is differentiable wherever a single function attains it;
- at points with a unique maximizer that is locally constant, differentiate $C^* = C(\theta^*, \cdot)$.

## Sources

- M. Taschereau-Dumouchel, "Cascades and fluctuations in an economy with an endogenous production network", *Review of Economic Studies* 93(2):1354–1392, 2026, <https://doi.org/10.1093/restud/rdaf036>: Section 6, Proposition 10. Page 1380.
