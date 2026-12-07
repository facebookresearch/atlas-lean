# Error threshold for R2 is stricter than for R1

This page compares two replicase types in the mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak. It asks how much mutation each type can withstand: the commensal replicase R1 helps every sequence in its protocell, but the altruistic replicase R2 does not help itself when alone.

**Model** (Bianconi, Zhao, Chen and Nowak 2013, mutation–selection–cell-division model). Sequences of two types live inside protocells. Type $A$ acts as a replicase and type $B$ does not. Every sequence replicates on its own; an $A$ copies without losing activity with probability $Q = (1 - \mu)^L$, where $\mu$ is the per-base error rate and $L$ the number of sites that must stay unchanged for activity, and otherwise produces a $B$. Back mutation $B \to A$ is neglected. A protocell containing $i$ sequences of type $A$ and $j$ of type $B$ divides when $i + j$ reaches a maximum size $M$, either into two daughter cells or into many (one sequence each). In a cell with no $A$, every sequence replicates at rate 1. Two replicase types are compared:

- $R_1$: one or more $A$ raises the rate of **all** sequences in the cell to $a > 1$;
- $R_2$: a single $A$ raises the rate of all **other** sequences to $a$ but not its own, while two or more $A$ raise every rate to $a$.

The error threshold of a replicase type is the condition on $Q$ (for given $\mu$, on $L$) under which the $A$ sequences are maintained in the population.

**Proposition.** For the altruistic replicase $R_2$, which does not help itself when alone, the threshold is strictly more demanding than for $R_1$.

## Depends on

- [Error threshold for the commensal replicase R1](error-threshold-for-the-commensal-replicase-r1.md)

## Proof depends on

None.

## Proof sketch

For $R_2$ a lone replicase is at a disadvantage relative to its cellmates, which the group benefit has to overcome.

## Sources

- G. Bianconi, K. Zhao, I. A. Chen and M. A. Nowak, "Selection for replicases in protocells", PLoS Computational Biology 9 (2013), e1003051, Results (paragraph on replicase R2, Figure 4), <https://doi.org/10.1371/journal.pcbi.1003051>, PMCID PMC3649988.
