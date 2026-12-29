# Third normal form through the subsets of the scheme

Let $F$ be a finite set of functional dependencies over a set $A$ of attributes with decidable
equality and $S$ a finite set of attributes. Then $S$ is in third normal form for $F$ if and only
if, for every member $X$ of the power set of $S$ and every attribute $a \in S$ with $a \notin X$
such that $F$ derives $X \to \{a\}$, either $F$ derives $X \to S$ or $a$ is prime in $S$ for $F$.
