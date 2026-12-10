# Composite risk differences add for mutually competing causes

Suppose there are two mutually competing causes of failure, indexed by $j=1,2$, and no loss to follow-up. Under assignment $a\in\{0,1\}$, let $F_j^a(t)=\Pr(T^a\le t,J^a=j)$ be each cause's [risk without elimination of the other cause](risks-with-and-without-elimination.md). Let $F_{1\cup2}^a(t)$ be the risk of a failure of either cause by $t$. Then, at the same time and in the same population,

$$F_{1\cup2}^1(t)-F_{1\cup2}^0(t)=\bigl(F_1^1(t)-F_1^0(t)\bigr)+\bigl(F_2^1(t)-F_2^0(t)\bigr).$$

In each treatment world the two cause-specific events are disjoint and their union is the composite event. Add their probabilities within that world and subtract across worlds. There is no independence assumption. This identity is on the risk-difference scale, not the hazard-ratio scale. It need not hold for the sum of two marginal event risks when both events can occur in one individual.

## Depends on

- [Risks with and without elimination of a competing event](risks-with-and-without-elimination.md)

## Proof depends on

- [Risks with and without elimination of a competing event](risks-with-and-without-elimination.md)

## Sources

- J. G. Young, M. J. Stensrud, E. J. Tchetgen Tchetgen and M. A. Hernán, “A causal framework for classical statistical estimands in failure-time settings with competing events,” *Statistics in Medicine* 39 (2020), 1199–1236, §4.2, equations (8), (10), (11) and the sentence following (11). [Journal article](https://doi.org/10.1002/sim.8471).
