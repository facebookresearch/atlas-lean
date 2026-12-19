# Error estimates and elimination bounds for linear ensembles

In optimistic elimination with $K$ base models, $d$ simplex features and horizon $H$, let $W^\ast$ attain the approximation error $\theta$ for the true environment $M^\ast$. The proof needs to control two outcomes of an iteration: the value loss on stopping and the number of times a new constraint can be imposed while retaining $W^\ast$.

Use the algorithm's notation for the optimistic choice $W_t$, policy $\pi_t$, value estimate $\hat v_t$, observed target $\hat y_t$ and prediction matrix $\hat Z_t$. Write $Z_t$ for the population mean of $\hat Z_t$ with the current choice fixed. Let $v_W$ be the optimal expected return in $M(W)$ and $v_{M^\ast}^{\pi_W}$ the return of its optimal policy in $M^\ast$, both from the common initial distribution.

## Expansion

- Separate the stagewise decomposition of $v_W-v_{M^\ast}^{\pi_W}$ from the bound in terms of $\langle W_t-W^\ast,Z_t\rangle$ and $H\theta$ at $W=W_t$ (Lemmas A.1 and A.3).
- State the episodic simulation comparison needed for Corollary A.4, checking how the per-stage reward error in Lemma A.2 accumulates over $H$ stages.
- Give the value loss bound $2H\theta$ for $\pi_{W^\ast}$ in $M^\ast$ (Corollary A.4).
- Separate the stopping guarantee from the lower bound on the prediction error when the test fails, assuming $W^\ast$ survives and each evaluation is accurate to $\varepsilon/4$ for accuracy parameter $\varepsilon$ (Lemma A.5).
- State the volume reduction for the minimum-volume ellipsoid enclosing the intersection of a centred ellipsoid with a symmetric slab (Lemma A.6, attributed there to Jiang et al., 2017).
- Give the survival and exploration-count bounds under the estimation conditions (Lemma A.7). The union bound in §A.2 needs at most $T$ exploration iterations for the $T$ of Theorem 4.1, which is the bound printed in (26). Lemma A.7 prints $\log(2d\sqrt K H/\varepsilon)$ in place of $\log(2\sqrt{2K}H/\varepsilon)$, and the volume comparison displayed just before (26) leads to a logarithm with an extra factor $d$. Settle the count with the $T$ of Theorem 4.1, or record that the argument gives only a larger count.
- State the concentration bound for $\hat v_t$ and the joint bound on the error of $\hat y_t$ and the prediction error of $\hat Z_t$ uniformly over $W\in\mathcal W_0$ (Lemmas A.8 and A.9). Apply each bound to the episodes of one batch conditionally on the history before that batch, since $W_t$ and $\pi_t$ depend on earlier batches.
- Bound the base-model continuation values used in Lemmas A.3 and A.9 at the states visited in $M^\ast$; the normalisation of total reward from the initial law alone does not give the bound $[0,1]^K$ that those lemmas use.
- In the volume argument, show that a neighbourhood of $W^\ast$ survives every elimination, and measure volumes relative to the affine subspace of matrices with unit column sums, where $\mathcal W_0$ lies, rather than in all $K\times d$ matrices.
- Count the final evaluation, after which the algorithm stops, in the union bound over iterations, together with the evaluations and exploration batches of the earlier iterations.

## Depends on

- [Episodic MDP with total reward in the unit interval](../is-normalized-episodic-mdp.md)
- [Linear combination of base models](linear-combination-of-base-models.md)
- [Parameter set of a linear combination of base models](../combination-params.md)
- [Linear combination of base models with feature-dependent weights](../combined-law.md)
- [Approximation error of a linear combination of base models](../combination-error.md)
- [Approximation error of a linear combination of base models is attained](../exists-is-min-on-combination-objective.md)
- [Optimistic elimination for linearly combined model ensembles](optimistic-elimination-for-linear-ensembles.md)
- [Ellipsoid with centre $a$ and matrix $A$](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/ellipsoid.md)
- [Volume of an ellipsoid](../../../../../Analysis/convex-analysis-and-variations/optimization-algorithms/ellipsoid-method/volume-ellipsoid.md)

## Proof depends on

- [Two-sided Hoeffding inequality for averages of bounded variables](../../../../../Probability/concentration-inequalities/hoeffding-s-inequality/measure-real-abs-avg-sub-ge-le.md) for the evaluation and target averages.
- [Matrix Bernstein inequality, Hermitian case](../../../../../Probability/concentration-inequalities/matrix-concentration-inequalities/matrix-bernstein.md) in dimension one for each centred matrix entry and its negative.
- [Countable subadditivity of a measure](../../../../../MeasureTheory/measures/measures-and-countable-additivity/measures/measure-i-union-le.md) for the union bound over the $dK$ entries.

## Sources

- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://proceedings.mlr.press/v108/modi20a/modi20a-supp.pdf), AISTATS 2020, PMLR 108, proceedings supplement, §4, Algorithm 1 and Theorem 4.1; §A.1, Lemmas A.1 to A.3, Corollary A.4 and Lemmas A.5 to A.9, (17) to (28); §A.2 for their use together. The attribution of the ellipsoid estimate is from Lemma A.6.
- N. Jiang, A. Krishnamurthy, A. Agarwal, J. Langford and R. E. Schapire, [*Contextual Decision Processes with low Bellman rank are PAC-Learnable*](https://proceedings.mlr.press/v70/jiang17c/jiang17c-supp.pdf), ICML 2017, PMLR 70, proceedings supplement, §D.2, Lemma 11, (29) and Fact 4, for the ellipsoid cut in Lemma A.6 of Modi et al.
- A. Modi, N. Jiang, A. Tewari and S. Singh, [*Sample Complexity of Reinforcement Learning using Linearly Combined Model Ensembles*](https://arxiv.org/abs/1910.10597v1), arXiv:1910.10597v1 (2019), §A.1, Lemmas A.1 to A.3, Corollary A.4 and Lemmas A.5 to A.9, (18) to (29).
