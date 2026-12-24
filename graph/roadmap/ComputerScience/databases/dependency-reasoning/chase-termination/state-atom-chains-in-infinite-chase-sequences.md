# Infinite chase sequences of the machine-simulating rule set contain recurring chains of state atoms

Whatever the database, an infinite fair restricted chase sequence of the rule set $R_M$ contains an infinite chain of state atoms, each produced from the previous one by a trigger, that starts in the database and passes through the designated state $q_r$ infinitely often.

**Lemma.** Let $M$ be a [machine](non-recurrence-through-a-machine-state.md) with a designated state $q_r$, let $R_M$ be its [rule set with emergency brakes](rule-set-simulating-a-machine.md), and let $D$ be any database. For every infinite [restricted chase sequence](restricted-chase-sequences.md) of $\langle R_M, D \rangle$, with result $F$ (the union of its fact sets), there is an infinite sequence $A_0, A_1, A_2, \dots$ of state atoms of $F$ such that $A_0 \in D$, $A_n \prec A_{n+1}$ for every $n$, and $A_i$ has the predicate $\mathsf{q_r}$ for infinitely many $i$.

## Depends on

- [Non-recurrence of a nondeterministic Turing machine through a state](non-recurrence-through-a-machine-state.md), for machines
- [The rule set that simulates a machine with emergency brakes](rule-set-simulating-a-machine.md), for $R_M$, state atoms and $\prec$
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)

## Proof depends on

None.

## Expansion

The source's proof (in the appendix) uses Lemma 43: in the result of an infinite restricted chase sequence of $\langle R_M, D \rangle$, only finitely many atoms have a given brake as last argument, so there are infinitely many brakes. Its proof uses fairness, the brake rule and Proposition 42 (once a brake created during the chase is real, only rules without existential variables add atoms ending with it). The rules that create state atoms have a state atom in their body, so $\prec$ makes the state atoms a forest whose roots lie in $D$; the rules that create brakes also create state atoms, so the forest is infinite, each state atom has finitely many successors, and König's lemma gives an infinite branch, which then has infinitely many atoms for $q_r$. A good expansion gives Proposition 42 and Lemma 43 pages of their own.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Lemma 21 in Section 4 ("Knowledge base termination"), with Proposition 42 and Lemma 43 and the proof of Lemma 21 in the appendix, in the numbering of that version.
