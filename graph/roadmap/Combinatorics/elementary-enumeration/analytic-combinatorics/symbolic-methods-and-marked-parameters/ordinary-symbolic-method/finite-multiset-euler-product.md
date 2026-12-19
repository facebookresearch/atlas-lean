# Euler product for the counting series of the multiset class of a finite class

Let $(B,w)$ be a finite combinatorial class with no object of size zero, and let $b_n=|B_n|$ for $n\ge1$, so that $b_n=0$ for all but finitely many $n$. In $\mathbb Z[[t]]$ the counting series of the multiset class of $B$ is

$$\sum_{n\ge0}|\mathrm{MSET}(B)_n|\,t^n=\prod_{\beta\in B}\bigl(1-t^{w(\beta)}\bigr)^{-1}=\prod_{n\ge1}(1-t^n)^{-b_n},$$

where $(1-t^m)^{-1}=\sum_{k\ge0}t^{mk}$ is the inverse of $1-t^m$ in $\mathbb Z[[t]]$ for $m\ge1$, and both products have finitely many factors different from $1$.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Multiset construction for unlabelled classes](multiset-construction.md)

## Proof depends on

- [Multiset class of a finite class as a product of sequence classes](multiset-class-as-product-of-sequences.md)
- [Ordinary marked series of a Cartesian product](../marked-generating-functions/marked-cartesian-product.md), with $d=1$ and the parameter $\xi\equiv0$, for the product rule
- [Ordinary generating function of a sequence class](sequence-generating-function.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009 (read in the authors' PDF dated 2008-10-03), [Theorem I.1, proof, "Multiset construction", Eq. (25), first line, p. 29 (the relation translates into generating functions by the product and sequence rules)](https://ac.cs.princeton.edu/home/AC.pdf).
