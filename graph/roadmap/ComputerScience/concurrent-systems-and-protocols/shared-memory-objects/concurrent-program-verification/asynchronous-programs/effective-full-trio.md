# Effective full trio

Let $\mathcal C$ be a class of languages over finite alphabets, with languages given by finite descriptions. It is a *full trio* if it is closed under intersection with languages recognized by finite automata, under images by word homomorphisms, and under inverse images by word homomorphisms. A word homomorphism $h:A^*\to B^*$ extends a map from letters of $A$ to finite words over $B$ by concatenation; letters may map to the empty word. The trio is *effective* if each closure operation computes a description in $\mathcal C$ from the description of the input language and a finite automaton or letter-to-word map specifying the other input. In the image operation the input language is over $A$, and in the inverse-image operation it is over $B$.

## Depends on

None.

## Proof depends on

None.

## Sources

- Rupak Majumdar, Ramanathan S. Thinniyam and Georg Zetzsche, “General Decidability Results for Asynchronous Shared-Memory Programs: Higher-Order and Beyond”, Logical Methods in Computer Science 18(4), 2022, doi:10.46298/lmcs-18(4:2)2022, arXiv:2101.08611v4, Section 2, “Language Classes and Full Trios”, pp. 2:4–2:5.
