# Smooth implicit-function schema

Let $y(z)=\sum_{n\ge0}y_nz^n$ be analytic at $0$ with $y_0=0$ and every $y_n$ a nonnegative real number. It belongs to the smooth implicit-function schema when $y(z)=G(z,y(z))$ near $0$ for a function $G$ of two complex variables with the following properties:

- $G(z,w)=\sum_{m,n\ge0}g_{m,n}z^mw^n$ is analytic on the polydisc $|z|<R$, $|w|<S$ for some $R,S>0$;
- every $g_{m,n}$ is a nonnegative real number, $g_{0,0}=0$, $g_{0,1}\ne1$, and $g_{m,n}>0$ for some pair $(m,n)$ with $n\ge2$;
- there are real numbers $r,s$ with $0<r<R$ and $0<s<S$ satisfying the characteristic system $G(r,s)=s$, $G_w(r,s)=1$, where $G_w$ is the partial derivative in $w$.

A combinatorial class belongs to the schema when its ordinary generating function (for an unlabelled class) or its exponential generating function (for a labelled class) does.

## Depends on

- [Counting sequence of a combinatorial class](../../symbolic-methods-and-marked-parameters/ordinary-symbolic-method/counting-sequence.md)
- [Exponential generating function of a labelled class](../../symbolic-methods-and-marked-parameters/labelled-symbolic-method/exponential-generating-function.md)
- [Holomorphic Germs At](../../../../../Analysis/complex-analysis/several-complex-variables/rings-of-convergent-power-series/holomorphic-germs-at.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§VII.4.1, Definition VII.4 with conditions (44)–(45), pp. 467–468, and the explanation of the condition on $g_{0,1}$, p. 468](https://ac.cs.princeton.edu/home/AC.pdf).
- Flajolet and Sedgewick, [authors' errata for the first edition](https://ac.cs.princeton.edu/errata/): an entry filed under p. 446 proposes replacing $g_{0,1}$ by $g_{1,0}$ in (44). This page follows the printed condition $g_{0,1}\ne1$ of (44) on p. 468, as do the explanation after (45) and footnote 7 on that page.
