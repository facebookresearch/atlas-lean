# Completeness of IDC for conditional interventional distributions

A conditional interventional distribution is identifiable exactly when moving the rule-2-eligible conditioning variables into the intervention leaves an identifiable joint effect, so the IDC algorithm is sound and complete.

**Theorem (Shpitser–Pearl, IDC).** Let $G$ be an ADMG over observed $V$, interpreted through finite discrete semi-Markovian models in which every variable has at least two values and the observational law is positive, and let $X,Y,Z\subseteq V$ be disjoint. Separation statements in an ADMG are m-separation (equivalently, d-separation in the canonical DAG obtained by replacing each bidirected edge by a latent common parent). Let $G_{\overline X\underline W}$ be $G$ with edges into $X$ and edges out of $W$ removed. IDC processes $Z$ as follows: if some $z\in Z$ satisfies $(Y\perp\!\!\!\perp z\mid X,Z\setminus\{z\})$ by m-separation in $G_{\overline X\underline{\{z\}}}$, it replaces the query by $P(y\mid\mathrm{do}(x,z),z\setminus\{z\})$ and repeats; this produces a unique maximal set $Z^\ast\subseteq Z$, independent of the order of moves. Then for values $z$ with $P(z\setminus z^\ast\mid\mathrm{do}(x,z^\ast))>0$, $P(y\mid\mathrm{do}(x),z)$ is identifiable if and only if $P(y,z\setminus z^\ast\mid\mathrm{do}(x,z^\ast))$ is identifiable, in which case

$$
P(y\mid\mathrm{do}(x),z)=\frac{P(y,z\setminus z^\ast\mid\mathrm{do}(x,z^\ast))}{\sum_{y'}P(y',z\setminus z^\ast\mid\mathrm{do}(x,z^\ast))},
$$

the joint effect being computed by ID.

## Expansion

Rule 2 of the do-calculus justifies replacing observation of each moved variable by intervention, and uniqueness of $Z^\ast$ follows because moving one eligible variable never destroys the eligibility of another. Completeness constructs, when the reduced joint effect is not identifiable, two models that also disagree on the conditional effect, using that no remaining variable satisfies the rule-2 condition. A good expansion adds pages for m-separation in ADMGs, the rule-2 reduction, uniqueness of $Z^\ast$, and the extension of hedges to conditional queries.

## Depends on

- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [Rule 2 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule2.md)
- [Rule 3 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule3.md)

## Proof depends on

- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [Rule 2 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule2.md)
- [Rule 3 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule3.md)
- [Hedge criterion: a hedge for the exact query blocks identification and ID fails only at hedges](hedge-criterion-for-non-identifiability.md)

## Sources

- I. Shpitser, J. Pearl, *Identification of conditional interventional distributions*, Proceedings of the 22nd Conference on Uncertainty in Artificial Intelligence (UAI 2006), pp. 437-444, 2006. Section 4 (IDC, Theorem on the unique maximal rule-2 set, completeness).
- I. Shpitser, J. Pearl, *Identification of conditional interventional distributions*, Proceedings of UAI 2006, 2006 (arXiv:1206.6876v1). Section 4 (IDC and its completeness theorem). <https://arxiv.org/abs/1206.6876v1>
