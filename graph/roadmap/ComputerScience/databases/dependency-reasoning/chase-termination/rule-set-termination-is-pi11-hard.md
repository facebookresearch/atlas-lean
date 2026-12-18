# Universal restricted chase termination of rule sets is Π¹₁-hard

The lower bound for universal restricted chase termination of rule sets: every set in $\Pi^1_1$ reduces to the set of finite rule sets all of whose fair restricted chase sequences, on every database, are finite.

**Lemma.** The class $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ of finite rule sets $R$ such that, for every database $D$, every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R, D \rangle$ is finite, coded by natural numbers, is $\Pi^1_1$-hard: every set in $\Pi^1_1$ reduces to it by a computable map, that is, by a many-one reduction.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), for many-one reductions

## Proof depends on

- [Robust non-recurrence through a state is Π¹₁-complete](robust-non-recurrence-is-pi11-complete.md)
- [Universal restricted chase termination of knowledge bases is Π¹₁-complete](restricted-chase-kb-termination-is-pi11-complete.md), for the rule set $R_M$ of its hardness proof, the databases $D_\rho$ that encode configurations, and the simulation results proved there

## Expansion

The source reduces [robust non-recurrence through a state](non-recurrence-through-a-machine-state.md) to $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ by the map $M \mapsto R_M$, where $R_M$ is the rule set built from the machine $M$ in the hardness proof for knowledge bases, and shows that $R_M \in \mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ exactly when $M$ is robust non-recurring through $q_r$.

*If $M$ is not robust non-recurring.* Some run of $M$ on a configuration $\rho$ visits $q_r$ infinitely often. For the database $D_\rho$ encoding $\rho$ (Definition 14), Proposition 16 of the source states that $R_M$ universally terminates on $D_\rho$ exactly when no run of $M$ on $\rho$ visits $q_r$ infinitely often, so $\langle R_M, D_\rho \rangle$ has an infinite chase sequence and $R_M \notin \mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$.

*If $R_M \notin \mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$.* Some database $D$, which need not encode a single configuration, gives an infinite chase sequence of $\langle R_M, D \rangle$. Its result contains an infinite chain $A_0 \prec A_1 \prec \cdots$ of state atoms with $A_0 \in D$ and infinitely many atoms for $q_r$ (Lemma 21). For each state atom $A$ not in $D$, the terms joined to the cell of $A$ by cell-successor atoms form a finite *bow tie* (Definition 27 and Lemma 28): a tree whose edges point towards one end of a distinguished edge and a tree whose edges point away from its other end. The maximal paths of the bow tie of $A_n$ give a finite nonempty set $\mathrm{configs}(A_n)$ of fact sets, each of which maps homomorphically into $D_\rho$ for some configuration $\rho$, and there is an injection from $\mathrm{configs}(A_{n+1})$ into $\mathrm{configs}(A_n)$ (Definition 29 and Lemma 30). The sizes of these sets therefore stop decreasing from some index $N$ on. For an element of $\mathrm{configs}(A_N)$ and a configuration $\rho$ into whose database it maps, the source builds an infinite fair chase sequence of $\langle R_M, D_\rho \rangle$ (Lemma 31). Then some run of $M$ on $\rho$ visits $q_r$ infinitely often (Lemma 22), so $M$ is not robust non-recurring through $q_r$.

A good expansion links pages for $R_M$, for the databases $D_\rho$ and for Proposition 16 and Lemmas 21 and 22, which the hardness proof for knowledge bases also uses, and gives pages of their own to bow ties and the sets $\mathrm{configs}(A_n)$ (Definitions 27 and 29) and to Lemmas 28, 30 and 31, with the two auxiliary lemmas of the appendix that their proofs use.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Lemma 25 in Section 5 ("Rule set termination"), with Definitions 27 and 29, Lemmas 28, 30 and 31 and Example 26 there, and Definition 14, Proposition 16 and Lemmas 21 and 22 in Section 4 ("Knowledge base termination"), in the numbering of that version.
