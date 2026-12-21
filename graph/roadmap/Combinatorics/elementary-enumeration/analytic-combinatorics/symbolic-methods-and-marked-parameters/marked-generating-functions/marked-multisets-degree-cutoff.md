# Degree cutoff for the marked multiset series

Fix a finite number $d\ge1$ of marks. Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$, and write $R=\mathbb Q[u_1,\ldots,u_d]$. For $n\in\mathbb N$, let $X^{(\le n)}=\{x\in X\mid w(x)\le n\}$, with the restricted size and marks. Let $A$ and $A^{(\le n)}$ be the ordinary marked series in $R[[t]]$ of the finite multisets of members of $X$ and of $X^{(\le n)}$, including the empty multiset, with sizes and marks added with multiplicity. Then for every $k\in\mathbb N$ with $k\le n$,

$$[t^k]A=[t^k]A^{(\le n)}.$$

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)

## Proof depends on

- [Combinatorial class](../ordinary-symbolic-method/combinatorial-class.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, pp. 27–30](https://ac.cs.princeton.edu/home/AC.pdf). The proof on p. 29 restricts the class to finitely many size layers. The multiset rule on p. 30 uses the same restriction. For additive marks see Theorem III.1 and its proof, pp. 165–166.
