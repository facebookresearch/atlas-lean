# Every well-founded relation is H-well-founded

This page compares two conditions on a binary relation: ordinary well-foundedness and H-well-foundedness, which asks for well-foundedness of the relation's homogeneous finite sequences under one-step extension.

Let $R$ be a binary relation on a set $I$. $R$ is *well-founded* if every property of elements that holds of an element $x \in I$ whenever it holds of all $y$ with $y \mathrel{R} x$ holds of every element of $I$. A finite sequence $\langle x_1, \dots, x_n \rangle$ in $I$ is *$R$-decreasing* if $x_{i+1} \mathrel{R} x_i$ for all $1 \le i < n$, and *$R$-homogeneous* if $x_j \mathrel{R} x_i$ for all $1 \le i < j \le n$; let $H(R)$ be the set of the $R$-homogeneous sequences. For $s = \langle x_1, \dots, x_n \rangle$ and $x \in I$, the one-step extension $\langle s, x \rangle$ is $\langle x_1, \dots, x_n, x \rangle$. $R$ is *H-well-founded* if every property of sequences that holds of a sequence $s \in H(R)$ whenever it holds of all the one-step extensions $\langle s, x \rangle$ of $s$ that lie in $H(R)$ holds of every sequence in $H(R)$.

**Proposition.** Every well-founded relation is H-well-founded, since an $R$-homogeneous sequence is in particular $R$-decreasing: induction on the last element of a sequence gives induction over one-step extensions.

## Sources

- S. Berardi, P. Oliva and S. Steila, "Proving termination of programs having transition invariants of height ω", *Proceedings of the 15th Italian Conference on Theoretical Computer Science (ICTCS 2014)*, CEUR Workshop Proceedings 1231, 2014, pp. 237–240, <https://ceur-ws.org/Vol-1231/short1.pdf>, Section 3 (statement that if $T$ is well-founded then $T$ is H-well-founded).
