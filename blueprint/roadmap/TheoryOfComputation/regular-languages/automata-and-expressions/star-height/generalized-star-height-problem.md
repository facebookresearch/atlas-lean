# Generalized star-height problem

Let $A$ be a finite alphabet. The *extended rational expressions* over $A$ are $\emptyset$, $1$ and the letters $a \in A$, and, for extended rational expressions $E$ and $F$, the expressions $E \cup F$, $EF$, $E^c$ and $E^*$. The *value* of an expression is the language it denotes, with $E^c$ denoting the complement in $A^*$ of the value of $E$. The *(generalized) star height* $h(E)$ of an expression is given by $h(\emptyset) = h(1) = h(a) = 0$, $h(E \cup F) = h(EF) = \max(h(E), h(F))$, $h(E^c) = h(E)$ and $h(E^*) = h(E) + 1$, and the generalized star height of a regular language $L \subseteq A^*$ is the least star height of an extended rational expression whose value is $L$.

The statement that every regular language over a finite alphabet, that is, every language accepted by a deterministic finite automaton over it, has generalized star height at most $1$: it is the value of some extended rational expression of [star height at most $1$](has-gen-height-le.md) over the same alphabet. The alphabet may be empty. Whether the statement holds is open: no regular language of generalized star height greater than $1$ is known.

## Remarks

Pin, Straubing and Thérien state the generalized star-height problem as the question whether there is an algorithm to compute the generalized star height of a given regular language, and give the statement above, in the form that no language of generalized star height greater than $1$ is known, as an instance of how little is known about it.

OpenAI's preprint *Generalized Star Height at Most Three* claims that every regular language over a finite alphabet has generalized star height at most $3$, with complement taken in the same free monoid. The source is an unrefereed preprint.

## Sources

- J.-É. Pin, H. Straubing and D. Thérien, Some results on the generalized star-height problem, *Information and Computation* 101 (1992), 219–250: Introduction, p. 219 (the generalized star-height problem, and that it is not known whether there is a language of generalized star height greater than $1$), and Section 1, pp. 221–222 (extended rational expressions, their value and their generalized star height), https://www.sciencedirect.com/science/article/pii/089054019290063L.
- OpenAI, *Generalized Star Height at Most Three*, OpenAI Math Release preprint, 25 September 2026, abstract, https://github.com/openai/math/blob/3344da59991ed94f9ba711217b29c1d760badfa6/preprints/Generalized-Star-Height-at-Most-Three-September-25-2026/article.pdf.
