# Finitely optimal sets characterize optimal martingale plans for bounded continuous costs

Let $\mu \preceq_C \nu$ be probability measures with finite first moment, let $c$ be continuous and bounded, and let $\pi$ be a martingale plan from $\mu$ to $\nu$. If $\pi(\Gamma) = 1$ for a set $\Gamma$ that is [finitely optimal](finitely-optimal-sets-irreducible-pairs-and-good-functions.md) for $c$, then $\pi$ is optimal. Together with [the variational lemma](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md), for such costs a martingale plan is optimal if and only if it is concentrated on a finitely optimal set.

## Depends on

- [Finitely optimal sets, irreducible pairs and good functions](finitely-optimal-sets-irreducible-pairs-and-good-functions.md)
- [The variational lemma for martingale optimal transport](../left-curtain-martingale-coupling/variational-lemma-for-martingale-optimal-transport.md)

## Proof depends on

- [Decomposition into irreducible components](decomposition-into-irreducible-components.md)
- [Reducing martingale optimal transport to irreducible components](reducing-to-irreducible-components.md)
- [Regular irreducible finitely optimal sets carrying a plan](regular-irreducible-finitely-optimal-sets.md)
- [Dual maximizers on an irreducible component](dual-maximizers-on-an-irreducible-component.md)
- [Integrating dual functions that differ from a convex function by bounded terms](integrating-dual-functions.md)

## Proof route

On an irreducible component with interval $I$, the proof restricts $\Gamma$ to a regular irreducible finitely optimal set carrying $\pi$, takes dual functions $\varphi, \psi, \Delta$ from the dual-maximizer proposition, sets $\chi(y) = \sup_x (\varphi(x) + \Delta(x)(y - x))$, uses the boundedness of $c$ to show that $\psi + \chi$ and $\varphi - \chi$ are bounded, and applies the integration corollary to conclude that $\pi$ is optimal on the component; the reduction corollary then gives optimality of $\pi$. A proof must also establish that $\chi$ is finite on $I$ (where $\psi$ may take the value $-\infty$), and how $\varphi$ is redefined off the projection of $\Gamma$, where it may be $-\infty$, so that the integration corollary applies on all of $I$.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Appendix A, Lemma A.2 and its proof in Section A.4.
