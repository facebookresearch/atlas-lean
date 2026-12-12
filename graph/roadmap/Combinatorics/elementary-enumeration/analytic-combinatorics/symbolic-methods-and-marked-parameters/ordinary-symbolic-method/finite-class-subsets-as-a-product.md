# Subsets of a finite class as a product of two-element classes

Let $(B,w)$ be a combinatorial class with finitely many objects, listed as $\beta_1,\dots,\beta_N$. For each $i$ let $E_i=\{\varepsilon,\beta_i\}$ be the class with two objects, the neutral object $\varepsilon$ of size $0$ and the object $\beta_i$ of size $w(\beta_i)$, that is, the disjoint sum of the one-object class $\{\varepsilon\}$ and the one-object class $\{\beta_i\}$. Let $E_1\times\cdots\times E_N$ be their Cartesian product, with the size of a tuple the sum of the sizes of its entries. The map sending a subset $U\subseteq B$ to the tuple whose $i$-th entry is $\beta_i$ if $\beta_i\in U$ and $\varepsilon$ otherwise is a bijection from the class of finite subsets of $B$, with the size $w(U)=\sum_{\beta\in U}w(\beta)$, onto $E_1\times\cdots\times E_N$, and it preserves size. The class of subsets of $B$ is therefore isomorphic to $\prod_{\beta\in B}(\{\varepsilon\}+\{\beta\})$.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Finite-subset construction for unlabelled classes](powerset-construction.md)
- [Disjoint sum of combinatorial classes](disjoint-sum.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", p. 28, equation (21) (the class of finite subsets of a finite class is isomorphic to the product of the classes $\{\epsilon\}+\{\beta\}$ over its objects $\beta$, with a neutral structure of size $0$)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
