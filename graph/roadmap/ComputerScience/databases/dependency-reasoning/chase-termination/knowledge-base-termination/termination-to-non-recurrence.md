# Universal chase termination reduces to empty-word non-recurrence

There is a computable many-one reduction from universal restricted chase termination of a knowledge base to non-recurrence through a designated state on the empty word. On input $\langle\Sigma,D\rangle$, where $\Sigma$ is a finite set of existential rules and $D$ is a database, the reduction produces a machine that first writes the encoding of $D$ and then runs $\mathcal M_\Sigma$, with the latter machine’s designated state $q_r$.

Every fair restricted chase sequence from $D$ under $\Sigma$ is finite if and only if every run of the resulting machine on the empty word visits $q_r$ only finitely often.

## Depends on

- [Restricted chase sequences and universal termination](../restricted-chase-sequences.md)
- [Non-recurrence through a designated machine state](state-non-recurrence.md)
- [A checkpoint machine for restricted chase derivations](checkpoint-machine.md)
- [Computable many-one reductions](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/Computability/Reduce.lean#L41 "ManyOneReducible")

## Proof depends on

- [Fair infinite chase sequences and recurrent checkpoint runs](fair-sequences-and-recurrent-runs.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §4, proof of Lemma 12.
