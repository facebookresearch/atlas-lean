# Mutation plus continuously differentiable selection gives an exact-simulation drift

Let $\theta_1, \theta_2 > 0$, let $\alpha(x) = \frac12[\theta_1(1 - x) - \theta_2 x]$ be the neutral drift with two-way mutation, and let $\eta : [0, 1] \to \mathbb{R}$ be continuously differentiable on the closed interval $[0, 1]$, with one-sided derivatives at $0$ and $1$. Then for every horizon $T > 0$ and starting frequency $x_0 \in [0, 1]$ the drift

$$\gamma(x) = \alpha(x) + x(1 - x)\,\eta(x)$$

belongs, with these $\theta_1, \theta_2$, to the class $\mathcal{WF}$ of [drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md). In particular, for all real $\sigma$ and $h$, the drift of the Wright–Fisher diffusion with two-way mutation and diploid selection,

$$\beta(x) = \frac12\bigl[\theta_1(1 - x) - \theta_2 x\bigr] + \sigma x(1 - x)\bigl[x + h(1 - 2x)\bigr],$$

belongs to $\mathcal{WF}$.

## Depends on

- [Drifts for exact rejection sampling of the Wright–Fisher diffusion](exact-simulation-drift-class.md)

## Proof depends on

- [Novikov and Kazamaki criteria for uniform integrability of stochastic exponentials](../../../../../../Probability/stochastic-calculus/stochastic-differential-equations/continuous-semimartingales-bdg-and-girsanov/novikov-and-kazamaki-martingale-criteria.md), for the density in (WF1) (its item 2)
- [Girsanov's theorem for bounded progressive drift](../../../../../../Probability/stochastic-calculus/it-s-formula/girsanov-theorem-for-bounded-progressive-drift.md), for the change of drift from $\alpha$ to $\gamma$
- [Yamada–Watanabe pathwise uniqueness for Hölder-type diffusion coefficients](../../../../../../Probability/stochastic-calculus/stochastic-differential-equations/yamada-watanabe-pathwise-uniqueness-holder-1-2-d.md) and [Yamada–Watanabe theorem: weak existence and pathwise uniqueness](../../../../../../Probability/stochastic-calculus/stochastic-differential-equations/yamada-watanabe-theorem-weak-existence-pathwise.md), for uniqueness in law of the solutions
- [Unique strong solution of the Wright–Fisher stochastic differential equation](../../../wright-fisher-diffusion-with-mutation/unique-strong-solution-of-the-wf-sde.md), for the solution of the neutral equation, the case without selection
- [Extreme value theorem](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-max-on.md) and [A continuous function attains its minimum on a nonempty compact set](../../../../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md), for the bounds of the continuous function $\tilde\phi$ on $[0, 1]$ in (WF3)
- [Derivative of a product of functions with values in a normed algebra](../../../../../../Analysis/calculus-in-normed-spaces/frechet-derivatives/derivative-of-a-product-in-a-normed-algebra.md), for $\gamma' - \alpha'$ in (WF2) and (WF3)

## Sources

- P. A. Jenkins and D. Spanò, Exact simulation of the Wright–Fisher diffusion, Ann. Appl. Probab. 27 (2017), 1478–1509, <https://doi.org/10.1214/16-AAP1236> (not read; unverified); read in arXiv:1506.06998v4, <https://arxiv.org/abs/1506.06998v4>: §5.3, equation (25) and Proposition 6, p. 21, with its proof, pp. 32–33; §5.3.1, p. 21, with equation (2), p. 2, for the diploid drift. In arXiv:1506.06998v2 (22 Jul 2016), Proposition 6, p. 21, asks for $\eta$ continuously differentiable on $(0, 1)$; v4, whose arXiv listing comment says that it corrects the statements of Propositions 6 and 7, asks for $[0, 1]$. The page states the closed-interval case: the statement of v4, and a special case of the v2 wording.
