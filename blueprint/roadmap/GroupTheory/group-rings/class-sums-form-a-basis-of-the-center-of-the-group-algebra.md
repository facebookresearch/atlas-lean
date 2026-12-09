# The class sums form a basis of the center of the group algebra

Let $G$ be a finite group and $F$ a field, and let $C_1, \ldots, C_t$ be the conjugacy classes of $G$. For each $i$ let $c_i = \sum_{a \in C_i} a$ be the class sum in the group algebra $F[G]$. Then $c_1, \ldots, c_t$ form a basis of the center of $F[G]$ as an $F$-vector space. In particular the dimension of the center of $F[G]$ is the number of conjugacy classes of $G$.

An element $\sum_{a \in G} m_a a$ of $F[G]$ is central exactly when the coefficient function $a \mapsto m_a$ is a class function on $G$.

## Expansion

Statement prerequisites:

- [Conjugacy class](../characters-of-finite-groups/burnside-s-p-a-q-b-theorem/conj-class.md), for conjugacy classes
- [Class functions on a group](../characters-of-finite-groups/irreducible-characters-and-class-functions/is-class-function.md), for the reformulation through class functions

Proof prerequisites:

- [Class functions on a group](../characters-of-finite-groups/irreducible-characters-and-class-functions/is-class-function.md), since conjugating $\sum_a m_a a$ by $g$ replaces $m_a$ by $m_{g^{-1} a g}$

## Sources

- J. S. Milne, *Group Theory*, version 4.01 (2025), <https://www.jmilne.org/math/CourseNotes/GT.pdf>, Proposition 7.38 and its proof, p. 114, and Remark 7.39.
