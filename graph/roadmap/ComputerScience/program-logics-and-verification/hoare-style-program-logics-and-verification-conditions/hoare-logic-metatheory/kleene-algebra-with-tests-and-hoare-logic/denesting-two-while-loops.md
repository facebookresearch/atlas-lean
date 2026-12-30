# Denesting two while loops

Let $b,c$ be tests and $p,q$ arbitrary elements of a Kleene algebra with tests. A bar denotes Boolean complement. Then

$$
(bp(cq)^*\bar c)^*\bar b
=\bar b+bp\bigl((b+c)(cq+\bar c p)\bigr)^*\overline{b+c}.
$$

The left-hand side is an outer loop on $b$ with body consisting of $p$ followed by a loop on $c$ with body $q$. The right-hand side first checks $b$: if it is false, skip; otherwise run $p$ and enter a loop on $b+c$ whose body chooses $q$ when $c$ holds and $p$ otherwise. When $p$ and $q$ are while-free, only one loop remains, inside the conditional. The identity needs neither fresh tests nor commutativity between a test and a program.

## Proof

By Boolean algebra and distributivity, $(b+c)(cq+\bar c p)=cq+\bar c bp$ and $\overline{b+c}=\bar c\bar b$. Set $r=cq$ and $t=\bar c bp$. For arbitrary Kleene algebra elements $x,y$, sliding is $x(yx)^*=(xy)^*x$, and denesting is $(x+y)^*=x^*(yx^*)^*$. Unfold the outer star, slide the factor $\bar c$ to the right, and then denest:

$$
\begin{aligned}
(bp r^*\bar c)^*\bar b
&=\bar b+bp r^*\bar c(bp r^*\bar c)^*\bar b\\
&=\bar b+bp r^*(t r^*)^*\bar c\bar b\\
&=\bar b+bp(r+t)^*\bar c\bar b.
\end{aligned}
$$

This is the simplified right-hand side.

## Depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md)

## Proof depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md) — Boolean laws and the Kleene star identities stated in the proof.

## Sources

- D. Kozen, "Kleene algebra with tests", *ACM Transactions on Programming Languages and Systems* 19(3):427–443, 1997, author copy <https://www.cs.cornell.edu/~kozen/Papers/kat.pdf>, §3.4, equations (34)–(38) (author-copy pp. 10–11); §2, equations (12), (19), and (20).
