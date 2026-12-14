# Degree cutoff for marked multiset products

Fix a finite number $d\ge1$ of marks. Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. Write $R=\mathbb Q[u_1,\ldots,u_d]$ and $W_x=t^{w(x)}\boldsymbol u^{\xi(x)}$. Let $A$ be the ordinary marked series of the finite multisets of members of $X$, including the empty multiset, with sizes and marks added with multiplicity.

For $n\in\mathbb N$, set

$$P_n=\prod_{\substack{x\in X\\w(x)\le n}}(1-W_x)^{-1}.$$

The product is finite, and each inverse is the unit inverse in $R[[t]]$. Then for every $k\le n$,

$$[t^k]A=[t^k]P_n.$$

Equivalently, $A-P_n$ has zero coefficients through degree $n$. Thus the weighted multiset product is well defined coefficientwise: its coefficients through degree $n$ are those of the finite product $P_n$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Multiset construction for unlabelled classes](../ordinary-symbolic-method/multiset-construction.md)

## Proof depends on

- [Ordinary marked series of sequences](marked-sequences.md)
- [Ordinary marked series of a Cartesian product](marked-cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [proof of the multiset rule in Theorem I.1, Eqs. (24)–(25), pp. 29–30, including the finite-degree limit argument; marked extension in Theorem III.1 and its proof, pp. 165–166; formal convergence in Appendix A.5, pp. 730–731](https://ac.cs.princeton.edu/home/AC.pdf).
- Mathlib at `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [formal geometric identity and coefficientwise summability in `PowerSeries.WithPiTopology`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/RingTheory/PowerSeries/PiTopology.lean#L152-L216).
