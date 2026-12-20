# Instrumental inequality and Balke-Pearl bounds

Consider a structural causal model with binary instrument $Z$, treatment $X$ and outcome $Y$ and a latent
variable $U$ with values in an arbitrary measurable space (finite or not), in which $Z$ is independent of
$U$, $X = f_X(Z, U)$, and $Y = f_Y(X, U)$ depends on $(X, U)$ only (no direct effect of $Z$ on $Y$). The binary values carry the σ-algebra of all subsets, and for each fixed input the
maps $u \mapsto f_X(z, u)$ and $u \mapsto f_Y(x, u)$ are measurable functions of the latent variable. Assume $P(Z = z) > 0$ for both values of $z$. Then:

1. **Instrumental inequality.** $\max_x \sum_y \max_z P(X = x, Y = y \mid Z = z) \le 1$ (Pearl 1995, Theorem 1, Eq. (3); for
   binary variables it is the four inequalities of Eq. (8)).
2. **Balke–Pearl bounds.** Writing the model through the distribution of the response types of $X$
   (four functions of $z$) and of $Y$ (four functions of $x$), the set of values of the average causal
   effect $P(Y = 1 \mid \mathrm{do}(X = 1)) - P(Y = 1 \mid \mathrm{do}(X = 0))$ compatible with the
   observed $P(x, y \mid z)$ is the interval between the optima of two linear programs over the
   sixteen response-type classes; the bounds are sharp, and Balke and Pearl give them in closed form as maxima and
   minima of linear expressions in the eight observed probabilities $P(y, x \mid z)$ (Balke and Pearl 1994, Section 4.1).

## Depends on

- [Finite recursive structural causal model](structural-causal-models-and-counterfactuals/finite-scm.md), with nodes in the order $Z, X, Y$, parents $\{Z\}$ of $X$ and $\{X\}$ of $Y$, and the latent variable $U$ as the noise of both $X$ and $Y$ (a shared noise value, not a latent node, so $U$ need not be binary); the noise of $Z$ is independent of $U$.
- [Surgery](structural-causal-models-and-counterfactuals/do-node.md) for $\mathrm{do}(X = x)$.
- [Solution of a structural causal model with node-wise noise](structural-causal-models-and-counterfactuals/solve-2.md) to evaluate $Y$ after surgery.
- [Measurable function](../../../MeasureTheory/measurable-spaces/measurable-spaces-and-measurable-functions/measurable-functions/measurable.md) for $u \mapsto f_X(z, u)$ and $u \mapsto f_Y(x, u)$ at each fixed $z$ and $x$.
- [Independent random variables](../../../Probability/foundations/independence-and-zero-one-laws/independent-events-and-random-variables/independence/i-indep-fun.md) for $Z$ and $U$.
- [Conditional Probability](../../../Biology/epidemiology/sensitivity-specificity-and-predictive-values/conditional-probability.md) given $Z = z$.
- [Linear program](../../../Geometry/convex-geometry/linear-and-integer-optimization/linear-programming/linear-program.md). Here the two programs minimise and maximise the average causal effect over nonnegative class weights that sum to one and reproduce the eight observed conditional probabilities.

## Proof depends on

- [Intermediate value theorem](../../../Analysis/real-functions/continuity-and-functional-equations/continuity-on-intervals/intermediate-value-theorem.md) for the values between the two optima.

## Sources

- J. Pearl, [*On the testability of causal models with latent and instrumental variables*](https://arxiv.org/pdf/1302.4976v1), UAI 1995, p. 437, Eq. (2), Theorem 1 (Eq. (3)) and Eq. (8).
- A. Balke and J. Pearl, [*Counterfactual probabilities: computational methods, bounds and applications*](https://arxiv.org/pdf/1302.6784v1), UAI 1994, Sections 4 and 4.1, pp. 49–51. The treatment is denoted by $D$ there. Equations (8)–(12) describe the effect and the response types; p. 51 gives the linear program in Eqs. (14)–(15) and the bounds in Eq. (16) and the following display.
- T. S. Richardson and J. M. Robins, [*ACE bounds; SEMs with equilibrium conditions*](https://arxiv.org/pdf/1410.0470v1), Statistical Science 29 (2014), Section 1, assumption (i), Theorem 2 and the paragraph following it (sharpness and the case $K = 2$). Theorem 2 is stated there with its proof referred to the authors' preprint *Assumptions and bounds in the instrumental variable model*.
- N. Finkelstein, R. Adams, S. Saria and I. Shpitser, [*Partial identifiability in discrete data with measurement error*](https://proceedings.mlr.press/v161/finkelstein21b/finkelstein21b.pdf), UAI 2021, Section 2, pp. 1799–1800, Eq. (1) and the intermediate value argument for linear objectives under linear constraints.
- A. Balke and J. Pearl, *Bounds on treatment effects from studies with imperfect compliance*, Journal of the American Statistical Association 92 (1997), pp. 1171–1176, Sections 2–3 (not read; unverified).
