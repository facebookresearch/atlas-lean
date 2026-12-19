# Zielonka's theorem on asynchronous automata

Concurrency can be implemented locally: over a finite distributed alphabet, every regular language closed under commuting independent actions is accepted by a deterministic automaton whose finitely many processes have finite local state sets.

**Theorem (Zielonka, 1987).** Let $\Sigma$ be a finite alphabet, $\mathcal{P}$ a finite set of processes, and $\mathrm{dom} : \Sigma \to 2^{\mathcal{P}}$ a map assigning to each action $a$ a nonempty set $\mathrm{dom}(a)$ of processes. Actions $a$ and $b$ are *independent* if $\mathrm{dom}(a) \cap \mathrm{dom}(b) = \emptyset$, and *trace equivalence* $\equiv$ is the least congruence on $\Sigma^*$ with $ab \equiv ba$ for all independent $a, b$; a language $L \subseteq \Sigma^*$ is *trace-closed* if it is a union of $\equiv$-classes. A *deterministic asynchronous automaton* over $(\Sigma, \mathrm{dom})$ consists of a finite nonempty set $S_p$ of local states for each $p \in \mathcal{P}$, for each $a \in \Sigma$ a partial function $\delta_a : \prod_{p \in \mathrm{dom}(a)} S_p \rightharpoonup \prod_{p \in \mathrm{dom}(a)} S_p$, an initial global state $s_0 \in \prod_{p \in \mathcal{P}} S_p$, and a set $F \subseteq \prod_{p \in \mathcal{P}} S_p$ of accepting global states. A global state $s$ has the transition $s \xrightarrow{a} s'$ when $\delta_a$ is defined at the restriction $s|_{\mathrm{dom}(a)}$ with value $s'|_{\mathrm{dom}(a)}$, and $s'_q = s_q$ for every $q \notin \mathrm{dom}(a)$. The automaton accepts the words $w$ that label a path from $s_0$ to a state of $F$. Then a language $L \subseteq \Sigma^*$ is accepted by some deterministic asynchronous automaton over $(\Sigma, \mathrm{dom})$ if and only if $L$ is regular and trace-closed. The construction of the automaton from a finite automaton for $L$ is effective.

## Expansion

The easy direction uses finiteness of $\mathcal{P}$ and of each $S_p$: the global states form the finite set $\prod_p S_p$, so the global transition system is a deterministic finite automaton and $L$ is regular. It is trace-closed because independent actions act on disjoint components and therefore commute: $s \xrightarrow{ab} s'$ if and only if $s \xrightarrow{ba} s'$. Allowing partial $\delta_a$ is harmless: adding a sink local state to each process, sending undefined transitions to the sinks of the processes involved and excluding sink-containing global states from $F$ gives an equivalent automaton with total transition functions.

The hard direction is Zielonka's construction. Each process keeps, as its local state, bounded information about the latest events it knows of in every process, so that the processes taking part in an action can jointly compute the value of a fixed monoid morphism recognizing $L$ on the prefix of the trace they jointly know. The core is the gossip property: comparing time stamps of the participants of an action determines which of them has the most recent information about each process, using only bounded local data. The number of local states produced is large.

Key unstated prerequisites needed before this node is ready for formalization:

- Distributed alphabets, the induced independence relation, trace equivalence and trace-closed languages.
- Regular languages as those recognized by deterministic finite automata, equivalently by finite monoids.
- Deterministic asynchronous automata, their global transition system, and the totalization of partial local transition functions.
- The time-stamping construction and the gossip lemma showing that bounded local knowledge suffices.

## Depends on

- [Kleene's theorem](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)

## Proof depends on

- [Kleene's theorem](../../../../TheoryOfComputation/automata-and-formal-languages/regular-languages-and-finite-automata/kleene-s-theorem/is-regular-iff-exists-regex.md)
- [Myhill–Nerode theorem, quotient form](../../../../TheoryOfComputation/automata-and-formal-languages/automaton-minimization-and-algebraic-theory/myhill-nerode-theorem/is-regular-iff-finite-nerode-class.md)

## Sources

- W. Zielonka, "Notes on finite asynchronous automata", RAIRO — Theoretical Informatics and Applications 21(2) (1987), 99–135, [https://doi.org/10.1051/ita/1987210200991](https://doi.org/10.1051/ita/1987210200991) (the main theorem: a trace-closed language is accepted by a finite deterministic asynchronous automaton if and only if it is regular).
