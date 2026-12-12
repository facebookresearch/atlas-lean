# Surjections with restricted fibre sizes

Let $A\subseteq\mathbb Z_{\ge1}$ and $B\subseteq\mathbb Z_{\ge0}$. Let $c_n$ count pairs $(r,f)$ with $r\in B$ and $f:[n]\twoheadrightarrow[r]$ whose fibre sizes all lie in $A$. In $\mathbb Q[[z]]$,

$$\sum_{n\ge0}c_n\frac{z^n}{n!}=\sum_{r\in B}\left(\sum_{a\in A}\frac{z^a}{a!}\right)^r.$$

Only $r\le n$ contributes in degree $n$. The term for $r=0$, if included, counts the empty surjection.

## Depends on

- [Exponential generating function of a labelled class](../labelled-symbolic-method/exponential-generating-function.md)

## Proof depends on

- [Surjections and ordered fibres](surjection-ordered-fibres.md)
- [Exponential generating function for labelled sequences of fixed length](../labelled-symbolic-method/labelled-sequence-fixed-length-egf.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.3.1, Eqs. (9) and (15), pp. 107 and 109](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.3.1, Proposition II.2, p. 110](https://ac.cs.princeton.edu/home/AC.pdf).
