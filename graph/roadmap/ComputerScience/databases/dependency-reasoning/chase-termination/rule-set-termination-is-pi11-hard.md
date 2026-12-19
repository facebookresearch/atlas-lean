# Universal restricted chase termination of rule sets is Π¹₁-hard

The lower bound for universal restricted chase termination of rule sets: every set in $\Pi^1_1$ reduces, by a computable many-one reduction, to the set of finite rule sets all of whose fair restricted chase sequences, on every database, are finite.

**Lemma.** The class $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$ of finite rule sets $R$ such that, for every database $D$, every [restricted chase sequence](restricted-chase-sequences.md) of $\langle R, D \rangle$ is finite, coded by natural numbers, is $\Pi^1_1$-hard under computable many-one reductions: for every set $A \subseteq \mathbb N$ in $\Pi^1_1$ there is a total computable function $f$ such that $x \in A$ exactly when $f(x)$ codes a rule set in $\mathsf{CT}^{\mathrm{rest}}_{R\,\forall}$. The reduction need not be injective, unlike the reductions in the completeness notion of the page on the analytical hierarchy. The source reduces robust non-recurrence through a state by the map that sends a machine $M$ with a designated state $q_r$ to its [rule set with emergency brakes](rule-set-simulating-a-machine.md) $R_M$.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), for many-one reductions
- [The rule set that simulates a machine with emergency brakes](rule-set-simulating-a-machine.md), for the reduction $M \mapsto R_M$

## Proof depends on

- [Robust non-recurrence through a state is Π¹₁-complete](robust-non-recurrence-is-pi11-complete.md)
- [The chase of the machine-simulating rule set on a configuration database](configuration-database-chase-simulates-the-machine.md)
- [A non-terminating chase of the machine-simulating rule set yields one on a configuration database](non-termination-reaches-a-configuration-database.md)

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Lemma 25 and its proof in Section 5 ("Rule set termination"), with Proposition 16 in Section 4 ("Knowledge base termination"), in the numbering of that version.
