# Completeness of the do-calculus for identifying interventional distributions

For finite discrete semi-Markovian causal models, whenever an interventional distribution is identifiable from every compatible model's positive observational law, the three rules of the do-calculus suffice to derive an observational formula for it.

**Theorem (completeness of the do-calculus).** Let $G$ be an acyclic directed mixed graph over observed variables $V$, each taking values in a finite set of at least two elements. A model compatible with $G$ is a finite discrete structural causal model with mutually independent exogenous variables $(U_j)_{j\in J}$ in which each observed variable is $v=f_v(\operatorname{pa}_G(v),U_{J_v})$ for some $J_v\subseteq J$, with $J_v\cap J_w\neq\varnothing$ only if $v\leftrightarrow w$ is an edge of $G$, and in which every observed configuration has positive probability. Independence of distinct exogenous variables is essential: correlated distinct latent parents would create confounding invisible in $G$. For disjoint $X,Y\subseteq V$, call $P(y\mid\mathrm{do}(x))$ identifiable in $G$ if any two compatible models with the same observational law $P(v)$ have the same $P(y\mid\mathrm{do}(x))$ for all $x,y$. If $P(y\mid\mathrm{do}(x))$ is identifiable in $G$, then there is a finite sequence of applications of rules 1–3 of the do-calculus, together with the axioms of probability, transforming $P(y\mid\mathrm{do}(x))$ into an expression involving only $P(v)$. Equivalently, the ID algorithm, which is sound, returns an expression exactly when the effect is identifiable, and each of its steps is a derivation in the do-calculus.

## Expansion

Soundness of ID, already a theorem of the graph, gives one direction. For completeness, when ID fails it exhibits a hedge for a query arising in its recursion, from which two compatible models agreeing on $P(v)$ but disagreeing on the effect are built; since every line of ID is justified by the do-calculus rules, identifiability implies a do-calculus derivation. A good expansion adds pages for the model class and the formal definition of identifiability, the translation of each line of ID into do-calculus steps, and the hedge construction.

## Depends on

- [Rule 1 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule1.md)
- [Rule 2 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule2.md)
- [Rule 3 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule3.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)

## Proof depends on

- [Rule 1 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule1.md)
- [Rule 2 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule2.md)
- [Rule 3 of the do-calculus](../../probabilistic-graphical-models/causal-bayesian-networks/do-calculus-rule3.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [Hedge criterion: a hedge for the exact query blocks identification and ID fails only at hedges](hedge-criterion-for-non-identifiability.md)

## Sources

- Y. Huang, M. Valtorta, *Pearl's calculus of intervention is complete*, Proceedings of UAI 2006, 2006 (arXiv:1206.6831v1). Main theorem (Section 4). <https://arxiv.org/abs/1206.6831v1>
- I. Shpitser, J. Pearl, *Identification of joint interventional distributions in recursive semi-Markovian causal models*, Proceedings of AAAI 2006, pp. 1219-1226, 2006. Section 5 (completeness of ID and of the do-calculus). [https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf](https://cdn.aaai.org/AAAI/2006/AAAI06-191.pdf)
