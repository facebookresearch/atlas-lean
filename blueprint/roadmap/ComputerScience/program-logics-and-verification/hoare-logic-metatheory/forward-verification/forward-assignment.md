# Forward assignment with an old-value witness

Use stores over one fixed arithmetic domain. Let $e$ be a total term of the first-order assertion language and $P$ a formula. Assignment changes only its target. For a variable $z$ fresh for $P,e,x$, the following formula defines exactly the final stores of `x := e` from $P$:

$$
\mathrm{SP}_{x:=e}(P)\quad\longleftrightarrow\quad
\exists z.\ P[z/x]\land x=e[z/x].
$$

In both the formula and the term, $[z/x]$ renames the free variable $x$ to $z$, avoiding capture. The free $x$ in the equality is the final value; the quantified $z$ ranges over the same domain and stands for the old value.

## Depends on

- [Final-state strongest postcondition](final-image.md)
- [Renaming free variables of a formula](../../../../Logic/first-order-logic/first-order-syntax/rename.md)
- [Renaming free variables of a term](../../../../Logic/first-order-logic/first-order-syntax/rename-term.md)

## Proof depends on

- [Truth of a renamed formula](../../../../Logic/first-order-logic/first-order-syntax/realize-rename.md): for a final store $t$ and witness $a$, the truth of $P[z/x]$ at $t[z\mapsto a]$ is the truth of $P$ under the valuation obtained by composing that store with the renaming.
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md): since $z$ is fresh for $P$, the composed valuation agrees on the free variables of $P$ with the initial store $s=t[x\mapsto a]$.

The same renaming preserves the value of the expression: evaluating $e[z/x]$ in $t[z\mapsto a]$ gives the value of $e$ in $s$. For an occurrence of $x$ both readings give $a$; other variables of $e$ keep their values. Function applications preserve the equality of their argument values, giving the claim by induction on $e$.

An execution supplies its old value of $x$ as $a$, so both conjuncts hold. Conversely, a witness reconstructs the initial store $s$: the first conjunct gives $P(s)$, and the second says that assigning the value of $e$ in $s$ to $x$ yields precisely $t$.

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Assignment”, and its worked assignment examples, pp. L11.7–L11.8.
