# Forward assignment with an old-value witness

Fix a first-order language with equality and a structure for it with domain $D$; a store assigns a value in $D$ to every variable. Let $e$ be a term and $P$ a formula of this language. Here `x := e` denotes the relation pairing each store $s$ with $s[x\mapsto v]$, where $v$ is the value of $e$ in $s$: only $x$ changes. The postcondition $\mathrm{SP}_{x:=e}(P)$ is the set of stores $t$ with $(s,t)$ in the relation of `x := e` for some store $s$ satisfying $P$. For a variable $z$ distinct from $x$ and not free in $P$ and not occurring in $e$, a store $t$ belongs to $\mathrm{SP}_{x:=e}(P)$ exactly when

$$
t\models\exists z.\ P[z/x]\land x=e[z/x].
$$

In both the formula and the term, $[z/x]$ renames the free variable $x$ to $z$, avoiding capture. The free $x$ in the equality is the final value; the quantified $z$ ranges over $D$ and stands for the old value. The display says that a set of stores and a formula agree at every store; it is not an identity of formulas.

## Expansion

Statement prerequisites:

- [Final-state strongest postcondition](final-image.md)
- [Renaming free variables of a formula](../../../../Logic/first-order-logic/first-order-syntax/rename.md)
- [Renaming free variables of a term](../../../../Logic/first-order-logic/first-order-syntax/rename-term.md)

Proof prerequisites:

- [Truth of a renamed formula](../../../../Logic/first-order-logic/first-order-syntax/realize-rename.md)
- [Truth depends only on the free variables](../../../../Logic/first-order-logic/first-order-syntax/realize-congr.md)

## Sources

- Frank Pfenning, [*Weakest Preconditions and Strongest Postconditions*](https://www.cs.cmu.edu/~15414/s23/s22/lectures/11-post.pdf), CMU 15-414, lecture 11 (2022), §5, “Assignment”, the rule and its three worked examples, pp. L11.7–L11.8; §6, the proof of both directions of the assignment law, pp. L11.8–L11.9.
