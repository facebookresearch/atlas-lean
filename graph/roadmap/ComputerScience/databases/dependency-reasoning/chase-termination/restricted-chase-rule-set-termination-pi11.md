# Universal restricted chase termination of rule sets is Π¹₁-complete

Deciding whether a finite set of existential rules has only finite fair restricted chase sequences on every database is complete for the class $\Pi^1_1$ of the analytical hierarchy.

**Theorem.** The class $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ of finite rule sets $R$ such that, for every database $D$, every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R, D \rangle$ is finite, coded by natural numbers, is $\Pi^1_1$-complete: it lies in $\Pi^1_1$, and every set in $\Pi^1_1$ reduces to it. The reductions of the source are computable maps between instances, that is, many-one reductions; the page on the analytical hierarchy defines completeness with injective reductions.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), for many-one reductions

## Proof depends on

- [Universal restricted chase termination of rule sets lies in Π¹₁](rule-set-termination-is-in-pi11.md)
- [Universal restricted chase termination of rule sets is Π¹₁-hard](rule-set-termination-is-pi11-hard.md)

## Remarks

The source's claims beyond the statement above. The source reports that the theorem contradicts an earlier published claim that $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ is $\Pi^0_2$-complete, whose upper bound rested on the assumption that universal termination of knowledge bases is recursively enumerable (Section 3, "Related Work"). It also replaces fairness by a stronger condition, under which every trigger loaded at a step becomes obsolete within as many further steps as there are loaded and not obsolete triggers at that step (*breadth-first chase sequences*, Definition 32), and shows that universal termination of rule sets for those sequences is in $\Pi^0_2$ (Theorem 34); it adds that the same argument works for any replacement of fairness whose violations a finite prefix of the derivation always witnesses (the remark after Theorem 34).

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Theorem 23 in Section 5 ("Rule set termination") with Lemmas 24 and 25, the discussion in Section 3 ("Related Work"), and Definition 32 and Theorem 34 in Section 6 ("An Alternative to Fairness to Simplify Restricted Chase Termination"), in the numbering of that version.
