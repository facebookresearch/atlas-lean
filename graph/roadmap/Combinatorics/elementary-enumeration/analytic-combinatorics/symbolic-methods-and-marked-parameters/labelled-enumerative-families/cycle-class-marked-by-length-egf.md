# Cycles of atoms marked by their length

Let $\mathcal C=\mathrm{CYC}(\mathcal Z)$ be the labelled class of cycles of atoms, and fix $d\ge1$. Give a cycle of $j$ atoms the parameter $e_j\in\mathbb N^d$ if $j\le d$ and $0$ if $j>d$; the parameter depends only on the size, so it is label-compatible. The exponential marked series of $\mathcal C$ in $\mathbb Q[u_1,\ldots,u_d][[z]]$ is

$$\sum_{j=1}^{d}u_j\frac{z^j}{j}+\sum_{j>d}\frac{z^j}{j}.$$

## Depends on

- [Labelled atomic class](../labelled-symbolic-method/labelled-atomic-class.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)
- [Compatibility of a parameter with labels](../labelled-marked-generating-functions/label-compatible-parameter.md)
- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)

## Proof depends on

- [Exponential generating function for labelled cycles of fixed length](../labelled-symbolic-method/labelled-cycle-fixed-length-egf.md)
- The class $\mathcal C$ is the disjoint union, over $j\ge1$, of the classes $\mathcal C_j$ of cycles of exactly $j$ atoms, and the parameter is constant on each $\mathcal C_j$.
- The objects of $\mathcal C_j$ all have size $j$ and parameter $e_j$ (or $0$ when $j>d$). By the page above with $X=\mathcal Z$ and $F(t)=t$, the EGF of $\mathcal C_j$ is $z^j/j$, so its marked series is $u_jz^j/j$ for $j\le d$ and $z^j/j$ for $j>d$. The series of the disjoint union is the sum over $j$.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.2.1, cycle construction, p. 103 (a cycle of $j$ atoms is counted up to rotation)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Theorem III.2 (union rule) and Example III.9, Eq. (29), p. 175](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
