# Removing extraneous left attributes

Let $F$ be a finite set of functional dependencies over a finite set $A$ of attributes with
decidable equality, $Y$ a finite set of attributes, $b_1, \dots, b_n$ a list of attributes and $X$ a
finite set of attributes. Set $X_0 = X$ and, for $i = 1, \dots, n$, let
$X_i = X_{i-1} \setminus \{b_i\}$ if $F$ derives $X_{i-1} \setminus \{b_i\} \to Y$ with Armstrong's
axioms, and $X_i = X_{i-1}$ otherwise. The result of removing extraneous left attributes from $X$ is
$X_n$.
