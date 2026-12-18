# Non-recurrence of a nondeterministic Turing machine through a state

A nondeterministic Turing machine is non-recurring through a designated state when none of the runs in question visits that state infinitely often; the runs in question are those on one word, those on every word, or those from every configuration.

**Machines.** A *(nondeterministic Turing) machine* is a triple $M = \langle Q, \Gamma, \delta \rangle$ of a finite set $Q$ of states that contains the *initial state* $q_0$, a finite tape alphabet $\Gamma \supseteq \{0, 1\}$ that does not contain the blank symbol $\sqcup$, and a transition function $\delta$ that maps each pair of a state $q \in Q$ and a symbol $s \in \Gamma \cup \{\sqcup\}$ to a set $\delta(q, s)$ of triples $\langle r, a, d \rangle$ with $r \in Q$, $a \in \Gamma$ and $d \in \{\mathrm{L}, \mathrm{R}\}$. So a machine never writes the blank, and it has no accepting or rejecting states.

**Configurations.** A *configuration* of $M$ is a tuple $\langle n, t, p, q \rangle$ of a natural number $n \ge 1$, a tape $t : \{1, \dots, n\} \to \Gamma \cup \{\sqcup\}$, a head position $p \in \{1, \dots, n\}$ and a state $q \in Q$; any symbol may stand in any cell, blanks included. Definition 5 of the source also asks that $t(n) = \sqcup$ and that only blanks follow a blank. This page leaves both conditions out, so that every step below leads from a configuration to a configuration. The reduction to rule-set termination runs on configurations in this sense: the database $D_\rho$ that encodes a configuration $\rho$ (Definition 14 of the source), the wild frontiers of Definition 17, the configurations of state atoms (Definition 45) and the configurations read off a chase result in the proof of Lemma 30 all take an arbitrary tape, and none of them uses either condition. The *starting configuration* on a word $w = w_1 \cdots w_k \in \{0, 1\}^*$ is $\langle k + 1, t, 1, q_0 \rangle$ with $t(i) = w_i$ for $i \le k$ and $t(k + 1) = \sqcup$; on the empty word $\varepsilon$ it is $\langle 1, t, 1, q_0 \rangle$ with $t(1) = \sqcup$.

**Steps and runs.** For a configuration $\rho = \langle n, t, p, q \rangle$, the set $\mathsf{Next}_M(\rho)$ contains, for each $\langle r, a, d \rangle \in \delta(q, t(p))$ with $d = \mathrm{R}$ or $p \ge 2$, the configuration $\langle n + 1, t', p', r \rangle$ where $t'(p) = a$, $t'(n + 1) = \sqcup$, $t'(i) = t(i)$ for every other $i \le n$, and $p' = p - 1$ if $d = \mathrm{L}$, $p' = p + 1$ if $d = \mathrm{R}$; it contains nothing else. Each step thus appends one blank cell, and no step moves left from the first cell. A *run* of $M$ on a configuration $\rho_1$ is a finite or infinite sequence $\rho_1, \rho_2, \dots$ of configurations with $\rho_{i+1} \in \mathsf{Next}_M(\rho_i)$ whenever $\rho_{i+1}$ is defined, and with $\mathsf{Next}_M(\rho_m) = \emptyset$ if the sequence is finite with last term $\rho_m$. A run *on a word* is a run on the starting configuration of that word. A run *visits* a state $q_r$ once for each of its terms whose state is $q_r$.

**Non-recurrence.** Let $q_r \in Q$. The machine $M$ is

- *non-recurring through $q_r$ on a word* $w \in \{0, 1\}^*$ if every run of $M$ on $w$ visits $q_r$ only finitely many times;
- *universally non-recurring through $q_r$* if it is non-recurring through $q_r$ on every word $w \in \{0, 1\}^*$;
- *robust non-recurring through $q_r$* if every run of $M$ on every configuration of $M$ visits $q_r$ only finitely many times.

The configurations in the last item are all the configurations above, including those that no run on a word reaches and those whose tape has a symbol after a blank. In all three notions an infinite run is allowed, provided that it visits $q_r$ only finitely many times.

## Depends on

None.

## Proof depends on

None.

## Sources

- David Carral, Lukas Gerlach, Lucas Larroque and Michaël Thomazo, "Restricted Chase Termination: You Want More than Fairness", *Proceedings of the ACM on Management of Data* 3(2) (PODS 2025), Article 109, 2025, <https://doi.org/10.1145/3725246>; read as arXiv:2505.16551v1, <https://arxiv.org/abs/2505.16551v1>: Section 2 ("Preliminaries"), Definitions 4 to 7 (machines, configurations, $\mathsf{Next}_M$ and runs) and the three non-recurrence notions in the paragraph "Computability Theory"; for the tapes the reduction uses, Definitions 14 and 17 in Section 4, Definition 45 in the appendix and the proof of Lemma 30 in Section 5; in the numbering of that version.
