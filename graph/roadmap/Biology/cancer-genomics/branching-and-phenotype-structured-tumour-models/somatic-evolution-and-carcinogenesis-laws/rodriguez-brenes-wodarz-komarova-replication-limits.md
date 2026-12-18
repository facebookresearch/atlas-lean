# Rodriguez-Brenes-Wodarz-Komarova theorem on minimizing cancer risk through tissue architecture and replicative limits

In hierarchical tissues with replication limits on differentiated cells, the risk of an escape mutant founding a growing clone is minimized by an explicit optimal number of compartments, balancing stem-cell divisions against transit amplification.

Consider a tissue in which stem cells feed a chain of $n$ transit-amplifying compartments, cells in compartment $i$ having at most a finite number of remaining divisions (replicative limit), and a mutation at rate $u$ per division allows a cell to escape the limit and divide as a linear birth–death process with birth rate exceeding death rate. The tissue produces a fixed number of differentiated cells per unit time, as in the source.

**Theorem (Rodriguez-Brenes–Wodarz–Komarova 2013).** Under the hypotheses above the expected number of escape events per unit time that found surviving clones is an explicit function $\Phi(n)$ of the architecture, obtained from survival probabilities $1 - d/b$ of the escape clones, and there is an optimal compartment number $n^*$ with

$$
\Phi(n^*) = \min_{n \ge 1} \Phi(n) ,
$$

which the source computes explicitly; architectures with too few compartments demand many stem divisions, and too many compartments accumulate escape opportunities in transit cells.

## Depends on

None.

## Proof depends on

- [Kendall's extinction probability for the birth–death process](../../../../Probability/branching-processes/linear-birth-death-process/extinction-prob.md)
- [Galton–Watson extinction criterion](../../../../Probability/branching-processes/galton-watson-process/extinction-prob-eq-one-iff.md)

## Expansion

A sound expansion replaces this node with planned pages covering:

1. Hierarchical compartment model with replicative limits
2. Survival probability of escape clones and the expected rate of successful escapes
3. Optimization of the number of compartments

## Sources

- [L. M. Rodriguez-Brenes, D. Wodarz and N. L. Komarova, *Minimizing the risk of cancer: tissue architecture and cellular replication limits*, J. R. Soc. Interface 10 (2013), 20130410](https://doi.org/10.1098/rsif.2013.0410)
