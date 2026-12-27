# Keys of a scheme are minimal under single removals

Let $F$ be a finite set of functional dependencies over a set $A$ of attributes with decidable
equality, and let $S$ and $K$ be finite sets of attributes. Then $K$ is a key of $S$ for $F$ if and
only if $K \subseteq S$, $F$ derives $K \to S$, and, for every $a \in K$, $F$ does not derive
$K \setminus \{a\} \to S$.
