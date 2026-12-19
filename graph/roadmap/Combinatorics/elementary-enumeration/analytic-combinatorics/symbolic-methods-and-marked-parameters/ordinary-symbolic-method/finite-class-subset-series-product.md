# Counting series of the finite subsets of a finite class

Let $(B,w)$ be a combinatorial class with finitely many objects and none of size zero, with counting sequence $(c_n)_{n\ge0}$, so $c_0=0$ and $c_n=0$ for all large $n$. The counting series of a class with counting sequence $(a_n)$ is $\sum_{n\ge0}a_nt^n$. The counting series of the class of finite subsets of $B$ is the polynomial

$$\sum_{U\subseteq B}t^{w(U)}=\prod_{\beta\in B}\bigl(1+t^{w(\beta)}\bigr)=\prod_{n\ge1}(1+t^n)^{c_n},$$

where $w(U)=\sum_{\beta\in U}w(\beta)$ is the size of the subset $U$ and only finitely many factors differ from $1$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Finite-subset construction for unlabelled classes](powerset-construction.md)

## Proof depends on

- [Subsets of a finite class as a product of two-element classes](finite-class-subsets-as-a-product.md)
- [Ordinary marked series of a Cartesian product](../marked-generating-functions/marked-cartesian-product.md), for the product rule, with the zero parameter vector ($d=1$, $\xi\equiv0$)
- [Ordinary marked series of a disjoint sum](../marked-generating-functions/marked-disjoint-sum.md), for the sum rule, with the zero parameter vector ($d=1$, $\xi\equiv0$)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", p. 28, equation (22) (the generating function of the product over the objects, from the combinatorial form of generating functions and the sum and product rules, and its regrouping by size)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
