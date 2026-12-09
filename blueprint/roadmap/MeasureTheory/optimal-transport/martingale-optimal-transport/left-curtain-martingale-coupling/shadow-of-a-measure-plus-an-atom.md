# The shadow of a measure plus an atom

In the notation of the [shadow](the-shadow-of-a-measure.md), let $\gamma \in \mathcal M$, $\delta$ an atom and $\gamma + \delta \preceq_E \nu$. Then $\delta \preceq_E \nu - S^\nu(\gamma)$ and

$$S^\nu(\gamma + \delta) = S^\nu(\gamma) + S^{\nu - S^\nu(\gamma)}(\delta).$$

## Depends on

- [The shadow of a measure](the-shadow-of-a-measure.md)

## Proof depends on

- [The shadow of finitely many atoms is built atom by atom](shadow-of-finitely-many-atoms.md)
- [Limits of shadows along increasing sequences](limits-of-shadows-along-increasing-sequences.md)
- [Approximating a measure from below in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/approximating-a-measure-from-below-in-the-convex-order.md)
- [Continuity of the shadow of an atom](continuity-of-the-shadow-of-an-atom.md)
- [Elementary relations in the convex order](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md)

## Proof

*Finitely supported $\gamma$.* Order the atoms of $\gamma$ first and $\delta$ last; [the atom-by-atom lemma](shadow-of-finitely-many-atoms.md) gives the shadow of $\delta$ in $\nu - S^\nu(\gamma)$, so $\delta \preceq_E \nu - S^\nu(\gamma)$, and

$$S^\nu(\gamma + \delta) = S^\nu(\gamma) + S^{\nu - S^\nu(\gamma)}(\delta).$$

*General $\gamma$.* Take finitely supported $\gamma^{(n)}$ increasing in the convex order, $\gamma^{(n)} \preceq_C \gamma$ and $\gamma^{(n)} \to \gamma$ in $\mathcal M$, by [the approximation lemma](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/approximating-a-measure-from-below-in-the-convex-order.md). Then $\gamma^{(n)} + \delta$ also increases, with $\gamma^{(n)} + \delta \preceq_C \gamma + \delta \preceq_E \nu$. By [the limit proposition](limits-of-shadows-along-increasing-sequences.md), $\nu^{(n)} = S^\nu(\gamma^{(n)}) \to \nu^{(\infty)} = S^\nu(\gamma)$ and $S^\nu(\gamma^{(n)} + \delta) \to S^\nu(\gamma + \delta)$ in $\mathcal M$. Hence

$$\sigma_n = S^{\nu - \nu^{(n)}}(\delta) = S^\nu(\gamma^{(n)} + \delta) - \nu^{(n)}$$

converges in $\mathcal M$ to $\sigma = S^\nu(\gamma + \delta) - \nu^{(\infty)}$. Each $\sigma_n$ lies below $\nu - \nu^{(n)}$ and has the mass $\alpha$ and barycenter $x$ of $\delta$, so the limit $\sigma$ lies below $\nu - \nu^{(\infty)}$ with mass $\alpha$ and barycenter $x$; by the atom criterion of the [elementary relations](../../../../Probability/correlation-inequalities/convex-order-and-martingale-couplings/elementary-relations-in-the-convex-order.md) $\delta \preceq_C \sigma$, so $\delta \preceq_E \nu - \nu^{(\infty)}$. The measures $\nu - \nu^{(n)}$ have the common mass $\nu(\mathbb R) - \gamma(\mathbb R)$ and converge to $\nu - \nu^{(\infty)}$; if that mass equals $\alpha$, all shadows of $\delta$ are the whole measures and $\sigma = \nu - \nu^{(\infty)} = S^{\nu - \nu^{(\infty)}}(\delta)$. Otherwise, after dividing all masses by $\nu(\mathbb R) - \gamma(\mathbb R)$, [the continuity of the shadow of an atom](continuity-of-the-shadow-of-an-atom.md) gives $\sigma_n \to S^{\nu - \nu^{(\infty)}}(\delta)$, so $\sigma = S^{\nu - \nu^{(\infty)}}(\delta)$, which is the claim.

## Sources

- M. Beiglböck and N. Juillet, "On a problem of optimal transport under marginal martingale constraints", *The Annals of Probability* 44(1):42–106, 2016, <https://doi.org/10.1214/14-AOP966>: Section 4.3, Lemma 4.16 and its proof.
