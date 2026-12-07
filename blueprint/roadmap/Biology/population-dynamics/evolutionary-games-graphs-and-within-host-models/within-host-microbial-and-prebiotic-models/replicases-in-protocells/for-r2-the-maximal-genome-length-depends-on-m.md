# For R2, the maximal genome length depends on M

This page concerns the altruistic replicase R2 in the mutation–selection–cell-division model of Bianconi, Zhao, Chen and Nowak. It asks whether the maximum number of sequences a protocell holds before it divides affects how long a replicase can be and still be maintained.

**Model** (Bianconi, Zhao, Chen and Nowak 2013, mutation–selection–cell-division model). Sequences of two types live inside protocells. Type $A$ acts as a replicase and type $B$ does not. Every sequence replicates on its own; an $A$ copies without losing activity with probability $Q = (1 - \mu)^L$, where $\mu$ is the per-base error rate and $L$ the number of sites that must stay unchanged for activity, and otherwise produces a $B$. Back mutation $B \to A$ is neglected. A protocell containing $i$ sequences of type $A$ and $j$ of type $B$ divides when $i + j$ reaches a maximum size $M$, either into two daughter cells or into many (one sequence each). For the replicase type $R_2$, a single $A$ raises the rate of all **other** sequences to $a > 1$ but not its own, while two or more $A$ raise every rate to $a$. In a cell with no $A$, every sequence replicates at rate 1.

The maximal maintainable $L$ is the largest number of invariant sites $L$ for which, at the given $\mu$ and $a$, the $A$ sequences are maintained in the population.

**Proposition.** For the altruistic replicase $R_2$, which does not help itself when alone, the maximal maintainable $L$ depends on $M$.

## Depends on

None.

## Proof depends on

None.

## Proof sketch

For $R_2$ a lone replicase is at a disadvantage relative to its cellmates, which the group benefit has to overcome; larger $M$ helps by making co-encapsulation of two replicases more likely.

## Sources

- G. Bianconi, K. Zhao, I. A. Chen and M. A. Nowak, "Selection for replicases in protocells", PLoS Computational Biology 9 (2013), e1003051, Results (numerical calculations of the error threshold over M), Discussion and Table 1, <https://doi.org/10.1371/journal.pcbi.1003051>, PMCID PMC3649988.
