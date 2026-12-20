# Feasibility of a bound on expected offspring inbreeding

Let $F$ be the fixed matrix of gene-dropping kinships of $n\ge 1$ candidate
parents, including self-kinships. Draw both parents independently with
replacement from the same distribution $c$ on the candidates. For a real
upper bound $C$ on expected offspring inbreeding, the feasible contributions
form the set

$$\mathcal C=\{c\in\Delta_n:c^\top F c\le C\},\qquad
\Delta_n=\{c\in\mathbb R^n:c_i\ge 0\text{ for all }i,\ \sum_i c_i=1\}.$$

The minimum of the weighted mean kinship $c^\top F c$ on $\Delta_n$ is
attained. The set $\mathcal C$ is compact for every $C$, and

$$\mathcal C\ne\varnothing\quad\Longleftrightarrow\quad
C\ge\min_{c\in\Delta_n}c^\top F c.$$

## Depends on

- [Expected offspring inbreeding under independent parental sampling](expected-offspring-inbreeding.md)
- [Gene-dropping kinship](../../quantitative-genetics/pedigree-kinship-and-inbreeding/gene-drop-kinship.md)
- [Standard simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex.md)
- [Weighted mean kinship](../inbreeding-and-regular-systems-of-mating/gene-diversity-in-samples-of-relatives/weighted-mean-kinship.md)

## Proof depends on

- [The center lies in the simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/simplex-center-mem-simplex.md)
- [Compactness of the simplex](../../../Analysis/convex-analysis-and-variations/optimality-conditions-duality-and-subdifferentials/convexity-constrained-optimization-and-stability/is-compact-simplex.md)
- [Closed preimages under continuous maps](../../../Topology/topological-spaces/continuity-at-a-point-and-on-a-set/continuous-iff-closed-preimages.md)
- [A closed subset of a compact space is compact](../../../Topology/compactness/closed-subset-compact.md)
- [A continuous function attains its minimum on a nonempty compact set](../../../Topology/compactness/extreme-value-theorem/exists-is-min-on.md)

## Sources

- [Background on optimal contributions with constrained coancestry](optimal-parental-contributions.md#sources).
