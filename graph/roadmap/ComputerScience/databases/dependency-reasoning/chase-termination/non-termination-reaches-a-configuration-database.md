# A non-terminating chase of the machine-simulating rule set yields one on a configuration database

If the restricted chase of the rule set $R_M$ fails to terminate on some database, however that database is structured, then it also fails to terminate on the database that encodes a single configuration of the machine.

**Lemma.** Let $M$ be a [machine](non-recurrence-through-a-machine-state.md) with a designated state $q_r$, and let $R_M$ be its [rule set with emergency brakes](rule-set-simulating-a-machine.md). If, for some database $D$, the pair $\langle R_M, D \rangle$ has an infinite [restricted chase sequence](restricted-chase-sequences.md), then there is a configuration $\rho$ of $M$ such that $\langle R_M, D_\rho \rangle$ has an infinite restricted chase sequence.

## Depends on

- [Non-recurrence of a nondeterministic Turing machine through a state](non-recurrence-through-a-machine-state.md), for configurations
- [The rule set that simulates a machine with emergency brakes](rule-set-simulating-a-machine.md), for $R_M$ and $D_\rho$
- [Restricted chase sequences and their termination](restricted-chase-sequences.md)

## Proof depends on

- [Infinite chase sequences of the machine-simulating rule set contain recurring chains of state atoms](state-atom-chains-in-infinite-chase-sequences.md)

## Expansion

The source's argument fills Section 5 after Lemma 25. Fix an infinite chase sequence of $\langle R_M, D \rangle$ with result $F$, and the chain $A_0 \prec A_1 \prec \cdots$ of state atoms given by Lemma 21, with $A_0 \in D$.

*Bow ties.* Let $T(F)$ be the set of terms of $F$ other than the brakes, and let $E_R$ be the relation on $T(F)$ of the pairs $(x, y)$ with $\mathsf R(x, y, w) \in F$ for some $w$; the atoms $\mathsf R(x, w, w)$ of $\beta(x, w)$ thus give no edge. For a state atom $A = \mathsf q(x, w)$ of $F$ that is not in $D$, $\mathrm{bowtie}(A)$ is the weakly connected component of $x$ in the directed graph $(T(F), E_R)$. A *bow tie* (Definition 27) is a directed graph $(V, E)$ with an edge $(x, y) \in E$, its *centre*, such that the weakly connected component $V_x^{-y}$ of $x$ in the subgraph induced on $V \setminus \{y\}$ is a directed tree rooted at $x$ for the reversed edges, the component $V_y^{-x}$ of $y$ in the subgraph induced on $V \setminus \{x\}$ is a directed tree rooted at $y$, and $V_x^{-y}$ and $V_y^{-x}$ partition $V$. By Lemma 28, for every state atom $A \in F \setminus D$, $\mathrm{bowtie}(A)$ is a finite bow tie, its centre comes from the $\mathsf R$-atom created together with $A$ by a move rule, its left part from the left copy rule, and its right part from the right copy rule except possibly the last edge of a maximal path, which may come from the end rule.

*Configurations of the chain.* For $n > 0$, with $A_n = \mathsf q(x, w)$, $\mathrm{configs}(A_n)$ is the set of the fact sets, one for each maximal path $(x_1, \dots, x_m)$ of $\mathrm{bowtie}(A_n)$, made of $A_n$, the atoms of $\beta(x_i, w)$ for $i \le m$, and the atoms of $F$ with predicate $\mathsf R$, $\mathsf 0$, $\mathsf 1$, $\mathsf{\sqcup}$ or $\mathsf{End}$ whose arguments other than the last all lie among $x_1, \dots, x_m$ and whose last argument is $w$ (Definition 29). By Lemma 30, for every $n > 0$, $\mathrm{configs}(A_n)$ is finite and nonempty, each of its elements maps homomorphically into $D_\rho$ for some configuration $\rho$, and there is an injective map $f_n$ from $\mathrm{configs}(A_{n+1})$ to $\mathrm{configs}(A_n)$ such that each $S$ can be generated from the atoms of $f_n(S)$. So the sizes of the sets $\mathrm{configs}(A_n)$, $n > 0$, are constant from some $N$ on. For an element of $\mathrm{configs}(A_N)$ and a configuration $\rho$ into whose database it maps, Lemma 31 builds an infinite fair restricted chase sequence of $\langle R_M, D_\rho \rangle$.

The proofs of Lemmas 28 and 30 also use Lemmas 48 and 49 of the appendix. A good expansion gives bow ties with Lemma 28, the sets $\mathrm{configs}(A_n)$ with Lemma 30, Lemma 31, and Lemmas 48 and 49 pages of their own.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Section 5 ("Rule set termination"), the proof of Lemma 25 with Example 26, Definitions 27 and 29 and Lemmas 28, 30 and 31, and Lemmas 48 and 49 in the appendix, in the numbering of that version.
