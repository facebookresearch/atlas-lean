# Fair infinite chase sequences and recurrent checkpoint runs

Let $\Sigma$ be a finite set of existential rules and $D$ a database. Some run of the checkpoint machine $\mathcal M_\Sigma$ on the encoding of $D$ visits its designated state $q_r$ infinitely often if and only if $\langle\Sigma,D\rangle$ has an infinite fair restricted chase sequence. The right-hand side requires that each trigger loaded at any stage becomes obsolete at some stage at or after it.

## Depends on

- [A checkpoint machine for restricted chase derivations](checkpoint-machine.md)
- [Restricted chase sequences and universal termination](../restricted-chase-sequences.md)

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), article 109 (PODS 2025), [open text, arXiv:2505.16551v1](https://arxiv.org/pdf/2505.16551v1), §4, Lemma 11.
