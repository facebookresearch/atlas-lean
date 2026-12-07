# Separating two words by a finite automaton

Fix a finite nonempty alphabet $\Sigma$. A deterministic finite automaton over $\Sigma$ is a tuple $M = (Q, \Sigma, \delta, q_0, F)$
where $Q$ is a finite nonempty set of states, $\delta : Q \times \Sigma \to Q$ is a complete transition function (defined on every
pair), $q_0 \in Q$ is the initial state and $F \subseteq Q$ is the set of accepting states. $M$ accepts a word $u \in \Sigma^*$ when
the state reached from $q_0$ by reading $u$ letter by letter lies in $F$, and its number of states is $|Q|$. The automaton $M$
*separates* two words $w, x \in \Sigma^*$ if it accepts exactly one of them.

For distinct words $w \ne x$ in $\Sigma^*$, $\operatorname{sep}(w, x)$ is the least number of states of a deterministic finite
automaton over $\Sigma$ that accepts $w$ and rejects $x$; such automata exist, for instance one accepting only the word $w$.

This is a quantity attached to a pair of words. It is different from the distinguishability of two states of one automaton, which
Nerode equivalence and minimization concern, and from the length of a word on which two given automata differ.

## Depends on

None.

## Proof depends on

None.

## Sources

- E. D. Demaine, S. Eisenstat, J. Shallit and D. A. Wilson, "Remarks on separating words", *Descriptional Complexity of Formal Systems (DCFS 2011)*, Lecture Notes in Computer Science 6808, Springer, 2011, pp. 147–157, doi:10.1007/978-3-642-22600-7_12, author version arXiv:1103.4513v1: Section 1, the automaton model (finite nonempty state set, nonempty alphabet, complete transition function), the
  definition of a DFA separating two words and the definition of $\operatorname{sep}(w, x)$.
