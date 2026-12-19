# Minimal covers through single removals

Let $F$ and $G$ be finite sets of functional dependencies over a set $A$ of attributes with
decidable equality. Then $G$ is a minimal cover of $F$ if and only if:

1. the right side of every dependency of $G$ has exactly one element;
2. $G$ is equivalent to $F$;
3. no dependency $g$ of $G$ is derivable from $G \setminus \{g\}$;
4. for every dependency $X \to Y$ of $G$ and every attribute $b \in X$, the dependency
   $X \setminus \{b\} \to Y$ is not derivable from $F$.
