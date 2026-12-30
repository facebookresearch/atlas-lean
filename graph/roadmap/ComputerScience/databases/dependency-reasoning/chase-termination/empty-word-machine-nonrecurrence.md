# Non-recurrence of a Turing machine on the empty word is Π¹₁-complete

Let $M=\langle Q,\Gamma,\delta\rangle$ be a nondeterministic one-tape Turing machine with finite state set $Q$ containing the initial state $q_0$, finite tape alphabet $\Gamma$ containing $0$ and $1$, and blank symbol $\sqcup\notin\Gamma$. For a state $q\in Q$ and scanned symbol $a\in\Gamma\cup\{\sqcup\}$, the transition table $\delta(q,a)$ is a set of triples giving a next state in $Q$, a written symbol in $\Gamma$, and a move of one cell left or right. The tape has positions $1,2,\ldots$; a move left from position $1$ is not a permitted step. There are no designated accept or reject states. On the empty word $\varepsilon$, the tape is initially blank, the head is at position $1$, and the state is $q_0$. A run takes permitted steps from this initial configuration; a finite run ends only where no such step is available.

For a designated state $q_r\in Q$, possibly equal to $q_0$, call $M$ non-recurring through $q_r$ on $\varepsilon$ if every run on $\varepsilon$ has only finitely many configurations in state $q_r$. An infinite run that eventually avoids $q_r$ does not violate non-recurrence.

**Theorem.** The set $\mathsf{NR}_\varepsilon$ of effective codes of pairs $(M,q_r)$ satisfying this condition is $\Pi^1_1$-complete under computable many-one reductions.

## Depends on

- [The first universal level of the analytical hierarchy](analytical-hierarchy-pi11.md)

## Proof depends on

- [Non-recurrence of computable marked b-trees is Π¹₁-complete](computable-marked-b-tree-nonrecurrence.md)
- [Well-foundedness of computable ω-trees is Π¹₁-complete](computable-omega-tree-well-foundedness.md)

## Proof sketch

**Membership.** Number the finitely many states of $M$. Form the tree of finite lists of state numbers that arise as the state histories of finite run prefixes on $\varepsilon$. Mark a nonempty list exactly when it ends in the number of $q_r$; leave the empty list unmarked. A finite search of the finitely branching computation tree decides whether any given list occurs, so this gives a computable marked b-tree. Every infinite run gives a branch. Conversely, for any infinite branch, restrict the computation tree to finite run prefixes whose state histories agree with that branch. This restricted tree has prefixes of every length and is finitely branching, so König’s lemma gives a single infinite run with the prescribed state history. It visits $q_r$ infinitely often exactly when the branch has infinitely many marked prefixes.

**Hardness.** From a computable $\omega$-tree $T$, build a machine that stores a nonempty list of natural numbers, initially the one-entry list $(0)$. It can increment the last entry without visiting $q_r$. If the current list is in $T$, it may instead append a zero and visit $q_r$ once. The membership test is computable from the tree code. Infinitely many visits yield infinitely many successive lists in $T$, each extending the list at the previous descent by one entry. Their union is an infinite branch. Conversely, along any infinite branch the machine can increment each new entry to the value specified by that branch and then descend. Thus the machine is non-recurring exactly when $T$ is well founded.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque, and Michaël Thomazo, “Restricted Chase Termination: You Want More than Fairness,” *Proceedings of the ACM on Management of Data* 3(2), Article 109 (PODS 2025), <https://doi.org/10.1145/3725246>. See the [versioned PDF](https://arxiv.org/pdf/2505.16551v1), Section 2, p. 4, Definitions 4–7 and “Computability Theory”; Appendix A.1, pp. 18–19, Proposition 39 and the reductions using Lemmas 36 and 38.
