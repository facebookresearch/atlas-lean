# Complete identification of counterfactual distributions (ID* and IDC*)

Joint and conditional counterfactual probabilities across different hypothetical worlds are identifiable from all experiments on a causal diagram exactly when the ID* and IDC* algorithms succeed.

**Theorem (Shpitser–Pearl, ID* and IDC*).** Let $G$ be an ADMG over observed variables $V$ with finite value sets of at least two elements, interpreted through finite discrete semi-Markovian models. For $W\subseteq V$ and a value $w$, let $P_w(v_{V\setminus W})=P(V\setminus W=v_{V\setminus W}\mid\mathrm{do}(w))$ be the experimental distribution of the unfixed variables, and let $P_\ast$ be the collection of all such distributions; assume each $P_w$ is strictly positive on $\prod_{v\in V\setminus W}\mathcal X_v$. Let $\gamma=y^1_{x^1}\wedge\dots\wedge y^k_{x^k}$ be a conjunction of counterfactual events, $y^i_{x^i}$ meaning that $Y^i$ takes value $y^i$ under $\mathrm{do}(x^i)$. ID* builds the counterfactual graph of $\gamma$ from the parallel-world graph of $G$, in which copies of a variable in different worlds share their latent parents, by merging two copies of a variable whenever they have the same observed parents after merging, the same value assignments to fixed parents, and share latent parents; it returns $0$ if the event is inconsistent, and otherwise either an expression for $P(\gamma)$ in terms of $P_\ast$ or failure. Then $P(\gamma)$ is identifiable from $P_\ast$ in every model compatible with $G$ if and only if ID* succeeds. For a conditional query $P(\gamma\mid\delta)$ with $P(\delta)>0$ in every compatible model, the analogous algorithm IDC* is sound and complete.

## Expansion

In the counterfactual graph, each c-component of the event corresponds to an experimental quantity unless two variables in the same c-component carry conflicting values, which signals non-identifiability; soundness follows from the counterfactual axioms, and completeness constructs pairs of models agreeing on $P_\ast$ but not on $P(\gamma)$. A good expansion adds pages for parallel-world graphs, the merging rule for copies sharing parents and noise, the conflict criterion and the conditional version.

## Depends on

- [Counterfactual probability given evidence](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)

## Proof depends on

- [Counterfactual probability given evidence](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/cf-prob.md)
- [Finite recursive structural causal model](../../probabilistic-graphical-models/structural-causal-models-and-counterfactuals/finite-scm.md)
- [Soundness of the ID algorithm](../../probabilistic-graphical-models/soundness-of-the-id-algorithm.md)
- [Hedge criterion: a hedge for the exact query blocks identification and ID fails only at hedges](hedge-criterion-for-non-identifiability.md)

## Sources

- I. Shpitser, J. Pearl, *Complete identification methods for the causal hierarchy*, Journal of Machine Learning Research 9:1941-1979, 2008. Sections 6-7 (counterfactual graphs, ID* and IDC*). [https://jmlr.org/papers/v9/shpitser08a.html](https://jmlr.org/papers/v9/shpitser08a.html)
- I. Shpitser, J. Pearl, *What counterfactuals can be tested*, Proceedings of UAI 2007, 2007 (arXiv:1206.5294v1). Sections 3-4. <https://arxiv.org/abs/1206.5294v1>
