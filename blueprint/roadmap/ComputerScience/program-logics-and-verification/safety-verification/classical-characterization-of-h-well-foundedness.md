# Classical characterization of H-well-foundedness

This page asks how, in classical logic, the inductive definition of H-well-foundedness of a binary relation relates to the absence of infinite chains of the relation's homogeneous finite sequences under one-step extension.

Let $R$ be a binary relation on a set $I$. A finite sequence $\langle x_1, \dots, x_n \rangle$ in $I$ is *$R$-homogeneous* if $x_j \mathrel{R} x_i$ for all $1 \le i < j \le n$; let $H(R)$ be the set of these sequences. For $s = \langle x_1, \dots, x_n \rangle$ and $x \in I$, the one-step extension $\langle s, x \rangle$ of $s$ is $\langle x_1, \dots, x_n, x \rangle$. $R$ is *H-well-founded* if every property of sequences that holds of a sequence $s \in H(R)$ whenever it holds of all the one-step extensions $\langle s, x \rangle$ of $s$ that lie in $H(R)$ holds of every sequence in $H(R)$. The finite prefixes of an infinite sequence $x_1, x_2, \dots$ of elements of $I$ are the finite sequences $\langle x_1, \dots, x_n \rangle$ for $n \ge 1$.

**Theorem.** Let $R$ be a binary relation on a set $I$, and consider the statement that $R$ is H-well-founded. Classically, this is equivalent to there being no infinite sequence of elements of $H(R)$ each obtained from the previous one by appending one element, that is, no infinite sequence $x_1, x_2, \dots$ all of whose finite prefixes lie in $H(R)$.

## Sources

- S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having transition invariants of height ω", *Proceedings of the 15th Italian Conference on Theoretical Computer Science (ICTCS 2014)*, CEUR Workshop Proceedings 1231, 2014, pp. 237–240, <https://ceur-ws.org/Vol-1231/short1.pdf>, Section 3 (H-well-foundedness as well-foundedness of $H(T)$ by one-step extension).
