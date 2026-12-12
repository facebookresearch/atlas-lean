# Word counts of a primitive deterministic automaton with one accepting state

Take a deterministic finite automaton over a finite alphabet, with state set $Q$, one transition from each state for each letter, initial state $q$ and exactly one accepting state $r$. Give each letter $x$ a nonnegative weight $w_x$. For $i,j\in Q$, let $G_{ij}$ be the sum of $w_x$ over transitions $i\xrightarrow{x}j$. Assume that some positive integer power of $G$ is entrywise positive. Let $L_n$ be the sum, over accepted words of length $n$, of the products of their letter weights; for unit weights this counts words.

Write $\lambda$ for the spectral radius of $G$, and take positive vectors $u,v$ with $Gu=\lambda u$ and $v^{\mathsf T}G=\lambda v^{\mathsf T}$. There is a real $\eta$ with $0\le\eta<\lambda$ such that

$$L_n=c\lambda^n+O(\eta^n)\qquad(n\to\infty),\qquad c=\frac{u_qv_r}{v^{\mathsf T}u}>0.$$

## Depends on

- [Language accepted from a DFA state](../../../../../TheoryOfComputation/regular-languages/automata-and-expressions/kleene-s-theorem/from-state.md)

## Proof depends on

- [Length generating functions of accepted words](accepted-word-length-resolvent.md)
- [Coefficients of walk generating functions for a primitive matrix](primitive-walk-coefficients.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, [*Analytic Combinatorics*](https://ac.cs.princeton.edu/home/AC.pdf), Cambridge University Press, first edition (2009). Definition I.11, p. 56; Proposition V.6(i) and (79), pp. 337–338, and the reduction of accepted words to paths indexed by their final state, pp. 339–340 (one entry for one accepting state). Definitions V.5–V.6 and Note V.31(ii), pp. 341–342 (positive power); Theorem V.7, second paragraph, p. 343 (additive estimate and positive coefficient for that entry); Lemma V.1, (91), p. 346 (its value). See also the automaton interpretation preceding Proposition V.7, p. 349.
