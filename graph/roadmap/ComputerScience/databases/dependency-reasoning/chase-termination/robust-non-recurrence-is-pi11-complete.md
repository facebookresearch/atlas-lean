# Robust non-recurrence through a state is Π¹₁-complete

Deciding whether a nondeterministic Turing machine has no run, from any configuration at all, that visits a given state infinitely often is complete for the class $\Pi^1_1$ of the analytical hierarchy.

**Theorem.** The set of pairs $\langle M, q_r \rangle$ of a machine $M$ and a state $q_r$ of $M$ such that $M$ is [robust non-recurring through $q_r$](non-recurrence-through-a-machine-state.md), that is, every run of $M$ on every configuration of $M$, reachable from a starting configuration or not, visits $q_r$ only finitely many times, is $\Pi^1_1$-complete under computable many-one reductions: with instances coded by natural numbers, it lies in $\Pi^1_1$, and for every set $A \subseteq \mathbb N$ in $\Pi^1_1$ there is a total computable function $f$ such that $x \in A$ exactly when $f(x)$ codes an instance in the set. The reductions need not be injective, unlike those in the completeness notion of the page on the analytical hierarchy.

## Depends on

- [Non-recurrence of a nondeterministic Turing machine through a state](non-recurrence-through-a-machine-state.md)
- [Analytical hierarchy](../../../../TheoryOfComputation/degrees-and-hierarchies/analytical-hierarchy/analytical-hierarchy.md), for the class $\Pi^1_1$
- [Mapping reductions are computed by multi-stack machines](../../../../TheoryOfComputation/computability/undecidable-properties-of-programs/halting-problem-and-rice-s-theorem/many-one-reducible-iff-exists-tm2.md), for many-one reductions

## Proof depends on

- [Universal non-recurrence through a state is Π¹₁-complete](universal-non-recurrence-is-pi11-complete.md)
- [Universal restricted chase termination of knowledge bases is Π¹₁-complete](restricted-chase-kb-termination-is-pi11-complete.md), for the $\Pi^1_1$-completeness of non-recurrence through a state on the empty word (Proposition 39 of the source), which belongs to that node's expansion

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Proposition 41 in Appendix A.2 (reductions between machine problems), in the numbering of that version.
