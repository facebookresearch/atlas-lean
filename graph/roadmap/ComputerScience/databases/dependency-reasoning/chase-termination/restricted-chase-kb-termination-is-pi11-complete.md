# Universal restricted chase termination of knowledge bases is Π¹₁-complete

A knowledge base $\mathcal K=\langle\Sigma,D\rangle$ consists of a finite set $\Sigma$ of existential rules and a finite database $D$ of variable-free, null-free relational atoms. Each rule is the universal closure of $B(\vec x,\vec y)\to\exists\vec z\,H(\vec y,\vec z)$, where the variable lists are pairwise disjoint, the body $B$ and head $H$ are finite null-free conjunctions of atoms with exactly the indicated variables, and $H$ is nonempty. Rules may have multiple head atoms. Use an effective coding of this syntax, with distinct names for predicates, constants, variables, and chase nulls.

A restricted chase step fires a loaded, nonobsolete trigger: its substituted body is present, but no assignment to its existential variables makes the whole substituted head present. Firing adds the head using fresh nulls for those variables. A derivation starts at $D$. It is a restricted chase sequence if it is fair: every trigger loaded at any stage is obsolete at that stage or at some later stage of the same derivation. In particular, the final fact set of a finite fair sequence has no loaded, nonobsolete trigger.

**Theorem.** The set $\mathsf{CTK}^{\mathrm{rest}}_{\forall}$ of codes of knowledge bases $\langle\Sigma,D\rangle$ for which every restricted chase sequence is finite is $\Pi^1_1$-complete under computable many-one reductions. The database $D$ is part of the input; the quantifier ranges over the fair chase sequences from this database, not over databases.

## Depends on

- [Restricted chase sequences and their termination](restricted-chase-sequences.md)
- [The first universal level of the analytical hierarchy](analytical-hierarchy-pi11.md)

## Proof depends on

- [Non-recurrence of a Turing machine on the empty word is Π¹₁-complete](empty-word-machine-nonrecurrence.md)

## Proof sketch

**Membership.** Compile $\langle\Sigma,D\rangle$ into a nondeterministic machine that starts on the empty word, writes an encoding of $D$, and guesses one restricted chase step at a time. Call the fact set after $i$ steps $F_i$, with $F_0=D$. The machine halts if no loaded, nonobsolete trigger remains. Keep a checkpoint $j$, initially zero. Once every trigger that was loaded and nonobsolete at $F_j$ is obsolete in the current fact set, advance $j$ by one and visit a designated state $q_r$. The trigger list at each checkpoint is finite, and obsolescence persists as facts are added. Thus fairness lets every checkpoint advance along an infinite fair derivation. Conversely, infinitely many visits to $q_r$ certify that the machine produced an infinite derivation and discharged every checkpoint, so the derivation is fair. This reduces universal termination to non-recurrence on the empty word.

**Hardness.** Given a machine $M$ and a designated state $q_r$, use the configuration database $D_\varepsilon$ for its initial configuration on the empty word $\varepsilon$ and the finite simulation rule set $\Sigma_M$ of Section 4. Tape cells, symbols, and head states are represented by facts indexed by a brake term. A transition from a state other than $q_r$ keeps the brake; a transition *out of* $q_r$ introduces a fresh brake. Copying rules propagate unchanged tape cells, and an end rule appends a blank cell. A rule for each brake eventually makes it real by fairness, supplying witnesses that block further existential growth under that brake.

A run visiting $q_r$ infinitely often can be simulated by keeping its current brake unreal long enough to build the next configuration. Each move to a fresh brake lets the schedule discharge obligations at older brakes without blocking the chosen run. The resulting infinite derivation is fair. Conversely, in an infinite fair chase, only finitely many facts have any given brake as their last argument. The tree of non-brake state atoms, joined by the transition firings that generate them, is then infinite and finitely branching. Along an infinite branch the brake cannot stay fixed forever. The branch therefore contains infinitely many departures from $q_r$. Starting with $D_\varepsilon$, the tape facts used by successive transitions are consistent with one machine run. Thus $\langle\Sigma_M,D_\varepsilon\rangle$ universally terminates exactly when $M$ is non-recurring through $q_r$ on $\varepsilon$.

## Remarks

Universal termination does not imply a uniform bound on the lengths of fair sequences from a given knowledge base. In Example 2, the rule that activates the brake can be delayed for arbitrarily many steps, but not forever in a fair sequence. An infinite branch of the tree of legal chase steps therefore does not by itself refute universal termination.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque, and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), Article 109 (PODS 2025), <https://doi.org/10.1145/3725246>. In the [versioned PDF](https://arxiv.org/pdf/2505.16551v1): Section 2, Definition 3; Section 4, Theorem 9, Definition 10, Lemmas 11–13, Definition 14, Proposition 16, and Lemmas 19, 21, and 22; Appendix B for the simulation proofs; and Section 1, Example 2, for unbounded finite sequence lengths.
- Used in the proof: [Correctness of the machine-to-chase simulation](https://arxiv.org/pdf/2505.16551v1#page=10), Proposition 16, proved using Lemmas 19 and 22.
