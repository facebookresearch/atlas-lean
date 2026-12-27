# A finite automaton for non-bad prefixes of a safety language

Let $L \subseteq \Sigma^\omega$ be a safety language over a finite nonempty
alphabet $\Sigma$. Suppose $L$ is $\omega$-regular, given by a
nondeterministic Büchi automaton with finite state set $Q$, initial states
$I \subseteq Q$, accepting states $F \subseteq Q$ and transitions
$\delta : Q \times \Sigma \to 2^Q$. An infinite word $a_0a_1\ldots$ belongs to
$L$ if and only if some sequence of states $q_0,q_1,\ldots$ starts in $I$,
satisfies $q_{i+1} \in \delta(q_i,a_i)$ for every $i \geq 0$ and visits a state
in $F$ infinitely often.

Consider the deterministic finite automaton whose states are subsets of $Q$.
It starts in $I$ and on a letter $a \in \Sigma$ moves from $S$ to
$\bigcup_{q \in S}\delta(q,a)$. A state $S$ is accepting exactly when the
Büchi automaton with initial set changed to $S$ accepts some infinite word.

This finite automaton recognizes the regular language of non-bad prefixes
of $L$: for every finite word $u$, the state reached after reading $u$ is
nonaccepting exactly when $u$ is bad for $L$ (verdict $\bot$). For the empty
word, the initial state $I$ is nonaccepting exactly when $L = \varnothing$.

## Depends on

- [Good and bad prefixes of infinite words](good-and-bad-prefixes.md)
- [Safety and co-safety languages](safety-and-co-safety-languages.md)
- [Untimed monitorability of infinite-word languages](untimed-monitorability.md)

## Sources

- O. Kupferman and M. Y. Vardi, "Model checking of safety properties", *Formal Methods in System Design* 19 (2001), 291-314, [author copy](https://www.cse.huji.ac.il/~ornak/publications/cav99.pdf), §§2.2-2.3, pp. 6-8, and §3, upper-bound construction in the proof of Theorem 3.1, p. 10.
- A. Bauer, M. Leucker and C. Schallhart, "Runtime verification for LTL and TLTL", *ACM Transactions on Software Engineering and Methodology* 20(4), Article 14, 2011, [author copy](https://www.pspace.org/a/publications/tosem-rv.pdf), §2.1, Definition 2.3, p. 10, and §2.3, the per-state emptiness test and the finite automaton built from it before Lemma 2.5, Lemma 2.5, pp. 11-12, and the paragraph on the on-the-fly power-set construction, p. 14, for Büchi automata of LTL formulas.
