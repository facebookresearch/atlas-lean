# A checkpoint machine for restricted chase derivations

For a finite set $\Sigma$ of existential rules write $A(F)$ for the $\Sigma$-triggers loaded and not obsolete at a finite fact set $F$. The nondeterministic machine $\mathcal M_\Sigma$ has a designated state $q_r$. It halts if its input does not encode a database. Otherwise it takes the encoded database as $F_0$ and starts two counters at $i=j=0$.

At stage $i$ it halts if $A(F_i)$ is empty. Otherwise it chooses a trigger in $A(F_i)$ and forms $F_{i+1}$ by adjoining its head facts, with fresh nulls for its existential variables. If every trigger in $A(F_j)$ is obsolete at $F_i$, it increases $j$ by one and visits $q_r$ once. It then increases $i$ by one and repeats. The test is against $F_i$, not the newly formed $F_{i+1}$.

## Depends on

- [Restricted chase sequences and universal termination](../restricted-chase-sequences.md)
- [Non-recurrence through a designated machine state](state-non-recurrence.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §4, Definition 10.
