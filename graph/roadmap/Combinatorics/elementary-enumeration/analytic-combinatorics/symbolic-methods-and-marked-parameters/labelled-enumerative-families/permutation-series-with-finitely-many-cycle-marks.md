# Permutation series with the first $d$ cycle lengths marked

Fix $d\ge1$. For a permutation $\sigma$ of $[n]$ let $m_j(\sigma)$ count its cycles of length $j$, fixed points included at $j=1$. In $\mathbb Q[u_1,\ldots,u_d][[z]]$,

$$\sum_{n\ge0}\frac{z^n}{n!}\sum_{\sigma\in\operatorname{Sym}([n])}\prod_{j=1}^{d}u_j^{m_j(\sigma)}=\exp\Bigl(\sum_{j=1}^{d}u_j\frac{z^j}{j}+\sum_{j>d}\frac{z^j}{j}\Bigr).$$

Cycles of length greater than $d$ carry no mark. The exponent has zero constant coefficient, and the empty permutation contributes the constant $1$. For $d=1$ the series counts permutations by their number of fixed points.

## Depends on

- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)
- [Full cycle type of a permutation of a finite set, fixed points included](../../../../../GroupTheory/permutation-groups/symmetric-groups/permutation-cycle-type.md)

## Proof depends on

- [Permutations as labelled sets of cycles](permutation-as-labelled-set-of-cycles.md)
- [Cycles of atoms marked by their length](cycle-class-marked-by-length-egf.md)
- [Marked generating function of a labelled set](../labelled-marked-generating-functions/marked-labelled-set-egf.md)
- The left side is the exponential marked series of the class of permutations with the parameter $(m_1,\ldots,m_d)$. By the first page above this class is the set construction on the class of cycles, with the parameter inherited from the parameter of a cycle of length $j$ ($e_j$ for $j\le d$, $0$ for $j>d$).
- The second page gives the exponential marked series of the cycles, $\sum_{j\le d}u_jz^j/j+\sum_{j>d}z^j/j$, and the set rule for marked series (Theorem III.2) turns this into the exponential of the same series.

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Theorem III.2, p. 175 (the set rule for exponential marked series)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Example III.9 and Eq. (29), p. 175 (cycles of one length marked)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.6, Eq. (39) and the remark after it, p. 187 (restricting all but finitely many $u_j$ to $1$), and Note III.22, p. 187 (the display of its limit)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
