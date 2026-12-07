# For R2, division into two is more permissive

This page concerns the altruistic replicase R2 in the mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak. It asks how the way a full protocell divides, into two daughter cells or into many, affects the error threshold of the replicase.

**Model** (Bianconi, Zhao, Chen and Nowak 2013, mutation–selection–cell-division model). Sequences of two types live inside protocells. Type $A$ acts as a replicase and type $B$ does not. Every sequence replicates on its own; an $A$ copies without losing activity with probability $Q = (1 - \mu)^L$, where $\mu$ is the per-base error rate and $L$ the number of sites that must stay unchanged for activity, and otherwise produces a $B$. Back mutation $B \to A$ is neglected. A protocell containing $i$ sequences of type $A$ and $j$ of type $B$ divides when $i + j$ reaches a maximum size $M$, either into two daughter cells (each sequence goes at random to one of them) or into many (one sequence each). For the replicase type $R_2$, a single $A$ raises the rate of all **other** sequences to $a > 1$ but not its own, while two or more $A$ raise every rate to $a$. In a cell with no $A$, every sequence replicates at rate 1.

The error threshold of a replicase type is the condition on $Q$ (for given $\mu$, on $L$) under which the $A$ sequences are maintained in the population.

**Proposition.** For the altruistic replicase $R_2$, which does not help itself when alone, division into two is more permissive than division into many.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

Binary fission keeps replicases together more often than fissioning into many vesicles, which is why it maintains more information.

## Sources

- G. Bianconi, K. Zhao, I. A. Chen and M. A. Nowak, "Selection for replicases in protocells", PLoS Computational Biology 9 (2013), e1003051, Results (paragraph on replicase R2, Figure 4), <https://doi.org/10.1371/journal.pcbi.1003051>, PMCID PMC3649988.
