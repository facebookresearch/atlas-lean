# Weighted Euler product for multisets

Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. Write $R=\mathbb Q[u_1,\ldots,u_d]$ and $W_x=t^{w(x)}\boldsymbol u^{\xi(x)}$. Let $A$ be the ordinary marked series of the finite multisets of members of $X$, including the empty multiset, with sizes and marks added with multiplicity. Then in $R[[t]]$,

$$A=\prod_{x\in X}(1-W_x)^{-1}.$$

For each $n$, only the finite set of objects with $w(x)\le n$ is needed in the product through degree $n$. The inverse in each factor is the unit inverse in $R[[t]]$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)

## Proof depends on

- [Degree cutoff for the marked multiset series](marked-multisets-degree-cutoff.md)
- [Ordinary marked series of sequences](marked-sequences.md)
- [Ordinary marked series of a Cartesian product](marked-cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof of the multiset rule, Eqs. (24)–(25), pp. 29–30; marked extension in Theorem III.1 and its proof, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [formal geometric identity in `PowerSeries.WithPiTopology`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/PiTopology.lean#L173-L185) with the discrete coefficient topology.
