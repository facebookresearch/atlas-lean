# Impossibility domains for binary aggregation

A set $X \subseteq \{0, 1\}^m$ of feasible yes/no evaluations of $m$ issues, with each issue taking both values in $X$, has the property that every issue-by-issue (IIA) and Paretian aggregation of profiles in $X$ into $X$ is dictatorial, for every finite society, if and only if $X$ is totally blocked and is not an affine subspace of $\{0, 1\}^m$ over the two-element field.

## Idea

Arrow's theorem, judgment aggregation over logically connected propositions and many other aggregation problems are instances of one model: individuals report feasible binary evaluations and society must output a feasible one, issue by issue. Total blockedness, the strong connectivity of a graph of conditional entailments between positions, propagates decisiveness from one issue to all others; affine subspaces are the exception, since there a parity of the positions of an odd set of individuals is always feasible. Dokow and Holzman show that these two conditions exactly characterize the feasibility constraints that force dictatorship, which yields [Arrow's impossibility theorem](../../arrow-s-impossibility-theorem/README.md) for strict preferences as a corollary.

## Statements

- [Characterization of impossibility domains](impossibility-domain-characterization.md)
- [Totally blocked feasible sets](totally-blocked-feasible-set.md): the graph condition in the characterization

## Sources

- E. Dokow and R. Holzman, "Aggregation of binary evaluations", *Journal of Economic Theory* 145(2) (2010), 495–511, <https://doi.org/10.1016/j.jet.2007.10.004>.
