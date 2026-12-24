# Universal restricted chase termination of rule sets lies in Π¹₁

The upper bound for universal restricted chase termination of rule sets: the set of finite rule sets all of whose fair restricted chase sequences, on every database, are finite is in $\Pi^1_1$.

**Lemma.** The class $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ of finite rule sets $R$ such that, for every database $D$, every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R, D \rangle$ is finite, coded by natural numbers, is in $\Pi^1_1$.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$

## Proof depends on

- [Universal non-recurrence through a state is Π¹₁-complete](universal-non-recurrence-is-pi11-complete.md)
- [Universal restricted chase termination of knowledge bases is Π¹₁-complete](restricted-chase-kb-termination-is-pi11-complete.md), for the machine $\mathcal M_R$ of its membership proof and its correspondence between recurring runs and infinite chase sequences (Definition 10 and Lemma 11 of the source)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Lemma 24 in Section 5 ("Rule set termination"), with Definition 10 and Lemma 11 in Section 4 ("Knowledge base termination"), in the numbering of that version.
