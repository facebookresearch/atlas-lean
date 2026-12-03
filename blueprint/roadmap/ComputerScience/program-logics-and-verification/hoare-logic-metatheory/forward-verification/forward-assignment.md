# Forward assignment with an old-value witness

Use stores over one fixed arithmetic domain, total expressions, and first-order assertions; assignment changes only its target. For a variable $z$ fresh for $P,e,x$, the following formula defines exactly the final stores of `x := e` from $P$:

$$
\mathrm{SP}_{x:=e}(P)\quad\longleftrightarrow\quad
\exists z.\ P[z/x]\land x=e[z/x].
$$

Substitution is capture-avoiding and replaces free occurrences. The free $x$ on the right is the final value; the quantified $z$ ranges over the same domain and stands for the old value. The other variables retain their values.

## Depends on

- [Final-state strongest postcondition](final-image.md)

## Proof depends on

A run supplies its old value of $x$ as witness. Conversely, replace the final value of $x$ by a witnessing $z$ to recover an initial store satisfying $P$ that produces the given final store.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Assignment”, and its worked assignment examples, pp. L11.7–L11.8.
