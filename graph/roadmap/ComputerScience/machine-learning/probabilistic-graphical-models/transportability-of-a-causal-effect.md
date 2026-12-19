# Transportability of a causal effect

Fix a selection diagram $D$ for a source population $\Pi$ and a target population
$\Pi^*$. Let $P$ and $P^*$ be their respective observational laws on the observed
variables, and let $I$ be the family of interventional laws available in $\Pi$.
An intervention $\mathrm{do}(x)$ replaces the equations for a set $X$ by the constants
$X=x$ and leaves the other equations unchanged.

For pairwise disjoint sets $X,Y,Z$ of observed variables, consider the target law of
$Y$ under $\mathrm{do}(x)$ conditional on $Z=z$, written $P^*(y\mid\mathrm{do}(x),z)$
at an outcome $y$. Take the conditional where it is defined; $Z=\varnothing$ means
no conditioning. This effect is **transportable** from $\Pi$ to $\Pi^*$ in $D$ if the
data $(P,P^*,I)$ determine it uniquely: any two pairs of populations inducing $D$
that agree on all these data must agree on the target effect.

## Depends on

- [Selection diagrams for two populations](selection-diagrams.md)
- [Intervention on a set of nodes in a structural causal model with node-wise noise](structural-causal-models-and-counterfactuals/do-set-2.md)
- [Identified functionals on a class of models](../causal-inference/identifiability-of-causal-quantities/identified-on.md)

## Proof depends on

None.

## Sources

- J. Pearl, [*The Do-Calculus Revisited*](https://arxiv.org/pdf/1210.4852), UAI 2012 keynote, §1.1, equation (1) and Definition 2 (intervention and identification), and §3, Definition 4 (transportability).
- J. Pearl and E. Bareinboim, [*External Validity: From Do-Calculus to Transportability Across Populations*](https://arxiv.org/pdf/1503.01603v1), Statistical Science 2014, electronic reprint, §§2.3–2.5 and 4.2, Definition 5 (target effect and available distributions).
