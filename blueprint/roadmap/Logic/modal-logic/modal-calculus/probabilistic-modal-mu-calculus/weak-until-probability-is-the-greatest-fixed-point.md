# Weak-until probability is the greatest fixed point

Let $M$ be a countable, finitely branching [discrete-time Markov chain](../../../temporal-logic/probabilistic-model-checking/discrete-time-markov-chains.md) on $S$. For two [positive-form PCTL state formulas](positive-form-pctl-with-weak-until.md) $\phi_1,\phi_2$, let $A$ and $B$ be their satisfaction sets, respectively. The function

$$s\longmapsto\Pr_s\{\pi:\pi\models\phi_1\,\mathsf W\,\phi_2\}$$

is the greatest fixed point of the [until probability operator](until-probability-operator.md) $F_{A,B}$ on the pointwise lattice $[0,1]^S$. Here $\Pr_s$ is the path measure from $s$. In particular, the event includes paths that stay in $A$ forever without ever visiting $B$.

## Depends on

- [Discrete-time Markov chains](../../../temporal-logic/probabilistic-model-checking/discrete-time-markov-chains.md)
- [Path measure of a discrete-time Markov chain](../../../temporal-logic/probabilistic-model-checking/path-measure.md)
- [Positive-form PCTL with weak until on Markov chains](positive-form-pctl-with-weak-until.md)
- [The until probability operator](until-probability-operator.md)
- [Greatest fixed point of a monotone map](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/gfp.md)

## Proof depends on

- [Measurability of a cylinder](../../../temporal-logic/probabilistic-model-checking/measurable-set-cylinder.md)
- [Markov property, set-integral form](../../../../Probability/markov-chains/markov-and-strong-markov-properties/markov-set-integral-shift.md)
- [Continuity of measures from below and from above](../../../../MeasureTheory/measures/measures-and-countable-additivity/continuity-of-measures/measure-continuity.md)
- [The greatest fixed point of a monotone map on a complete lattice](../../../../Order/fixed-points-domain-theory/knaster-tarski-fixed-point-theorem/is-greatest-gfp.md)

## Sources

- P. Castro, C. Kilmurray and N. Piterman, “Tractable probabilistic μ-calculus that expresses probabilistic temporal logics”, *STACS 2015*, LIPIcs 30, pp. 211–223, [doi:10.4230/LIPIcs.STACS.2015.211](https://doi.org/10.4230/LIPIcs.STACS.2015.211), §2, pp. 212–213 (countable states, finite successor sets, and weak until); §3, p. 214 (greatest fixed-point semantics); §3.2, Lemma 3, p. 215 (weak-until clause with $\nu$). The [authors’ extended copy](https://www.cse.chalmers.se/~piterman/publications/2015/CKP15.pdf), Appendix A, p. 15, proof of Lemma 3, gives the weak-until horizon recursion and greatest-fixed-point characterization explicitly.
