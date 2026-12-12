# Multiset class of a finite class as a product of sequence classes

Let $(B,w)$ be a finite combinatorial class with no object of size zero, that is, $B$ is a finite set and $w(\beta)\ge1$ for every $\beta\in B$. For a multiset $M$ of the multiset class $\mathrm{MSET}(B)$ and $\beta\in B$, let $k_\beta(M)$ be the number of occurrences of $\beta$ in $M$, that is, the number of positions holding $\beta$ in any list representing $M$. Then $M\mapsto(k_\beta(M))_{\beta\in B}$ is a bijection from $\mathrm{MSET}(B)$ onto the set $\mathbb N^B$ of all families of nonnegative integers indexed by $B$, and the size of $M$ is $\sum_{\beta\in B}k_\beta(M)\,w(\beta)$.

Equivalently, let $\mathrm{SEQ}(\{\beta\})$ be the sequence class over the class with the single object $\beta$ of size $w(\beta)$, whose list of length $k$ has size $k\,w(\beta)$. Then $\mathrm{MSET}(B)$ is in size-preserving bijection with the Cartesian product $\prod_{\beta\in B}\mathrm{SEQ}(\{\beta\})$: a multiset is sorted along a fixed listing $\beta_1,\beta_2,\ldots$ of $B$ into a run of copies of $\beta_1$, followed by a run of copies of $\beta_2$, and so on.

## Depends on

- [Combinatorial class](combinatorial-class.md)
- [Cartesian product of combinatorial classes](cartesian-product.md)
- [Sequence construction for unlabelled classes](sequence-construction.md)
- [Multiset construction for unlabelled classes](multiset-construction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009 (read in the authors' full text, typeset 3 October 2008), [Theorem I.1, proof, "Multiset construction", Eq. (24), p. 29 (the multiset class of a finite class $B$ with $B_0=\emptyset$ as the product of the sequences of its single elements)](https://ac.cs.princeton.edu/home/AC.pdf).
