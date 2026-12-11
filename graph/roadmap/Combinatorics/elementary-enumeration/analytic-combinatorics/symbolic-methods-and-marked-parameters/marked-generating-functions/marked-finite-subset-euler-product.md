# Weighted Euler product for finite subsets

Let $(X,w)$ be a combinatorial class with no size-zero objects and marks $\xi:X\to\mathbb N^d$. Write $R=\mathbb Q[u_1,\ldots,u_d]$ and $W_x=t^{w(x)}\boldsymbol u^{\xi(x)}$. Let $A$ be the ordinary marked series of the finite subsets of $X$, including the empty subset, with size and marks added over the members. Then in $R[[t]]$,

$$A=\prod_{x\in X}(1+W_x).$$

This denotes a coefficientwise product: for every $n$, its coefficients through degree $n$ are those of the finite product over $x$ with $w(x)\le n$.

## Depends on

- [Inheritance of a parameter under unlabelled constructions](inherited-parameter.md)
- [Ordinary generating function of a marked class](ordinary-marked-series.md)
- [Finite-subset construction for unlabelled classes](../ordinary-symbolic-method/powerset-construction.md)

## Proof depends on

- [Ordinary marked series of a disjoint sum](marked-disjoint-sum.md)
- [Ordinary marked series of a Cartesian product](marked-cartesian-product.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof of the powerset rule, Eqs. (21)–(23), pp. 28–29; marked extension in Theorem III.1 and its proof, pp. 165–166](https://ac.cs.princeton.edu/home/AC.pdf).
