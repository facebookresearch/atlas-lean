# A stored test can replace a loop guard

Let $b,c$ be tests and $p,s$ arbitrary elements of a Kleene algebra with tests. Write $\bar a$ for the complement of a test $a$, and let $E=bc+\bar b\bar c$. Then

$$
sE(bp\,sE)^*\bar b=sE(cp\,sE)^*\bar c.
$$

Thus, after inserting the same save $sE$ before the loop and after $p$ in its body, the guard can be changed from $b$ to $c$. The equality needs no commutativity assumption and remains valid when the same postcomputation is appended to both sides. In the program transformation $s$ and $c$ are fresh. If the new guard must commute with a following program $q$, the additional equation $cq=qc$ is imposed for that purpose, not for this identity.

## Proof

Put $u=ps$. For arbitrary Kleene algebra elements $x,y$, the sliding identity is $x(yx)^*=(xy)^*x$. Sliding turns the two expressions after their common leading $s$ into $(Ebu)^*E\bar b$ and $(Ecu)^*E\bar c$, respectively. Boolean algebra gives $Eb=Ec=bc$ and $E\bar b=E\bar c=\bar b\bar c$, so both expressions equal $(bcu)^*\bar b\bar c$.

## Depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md)

## Proof depends on

- [Kleene algebras with tests](kleene-algebras-with-tests.md) — Boolean laws and the Kleene star sliding identity stated in the proof.

## Sources

- D. Kozen, "Kleene algebra with tests", *ACM Transactions on Programming Languages and Systems* 19(3):427–443, 1997, author copy <https://www.cs.cornell.edu/~kozen/Papers/kat.pdf>, §3.5, equations (40)–(41) and the derivation immediately following them (author-copy p. 12); §2, equation (19).
