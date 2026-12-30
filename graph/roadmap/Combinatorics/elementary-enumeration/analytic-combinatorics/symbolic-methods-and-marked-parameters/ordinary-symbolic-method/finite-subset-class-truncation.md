# Finite subsets of a class and of its truncation at size m

Let $(B,w)$ be a combinatorial class with no object of size zero, let $m\ge0$, and let $B^{(\le m)}$ be the class of the objects of $B$ of size at most $m$, with the same sizes; it has finitely many objects, since $B$ has finitely many objects of each size. Write $A$ for the class of finite subsets of $B$ and $A^{(\le m)}$ for the class of finite subsets of $B^{(\le m)}$, with the counting series $A(t)$, $A^{(\le m)}(t)$, $B(t)$ and $B^{(\le m)}(t)$, where the counting series of a class with counting sequence $(a_n)$ is $\sum_{n\ge0}a_nt^n$. Then

$$A(t)=A^{(\le m)}(t)+O(t^{m+1})\qquad\text{and}\qquad B(t)=B^{(\le m)}(t)+O(t^{m+1}),$$

where $O(t^{m+1})$ stands for a series with no term of degree at most $m$. In words, each coefficient $[t^n]A(t)$ depends only on the objects of $B$ of size at most $n$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Finite-subset construction for unlabelled classes](powerset-construction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", p. 29 (each $A_n$ depends only on the $B_j$ with $j\le n$; the truncations $B^{{(\le m)}}$ and $A^{{(\le m)}}=\operatorname{{PSET}}(B^{{(\le m)}})$ agree with $B$ and $A$ up to terms of degree above $m$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
