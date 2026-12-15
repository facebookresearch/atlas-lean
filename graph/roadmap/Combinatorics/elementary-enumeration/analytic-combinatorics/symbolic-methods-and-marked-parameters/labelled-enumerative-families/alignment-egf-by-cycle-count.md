# Alignments by size and number of cycles

An alignment on $[n]$ is an ordered list of directed cycles on disjoint nonempty label sets that partition $[n]$. Cycles are taken up to rotation only, and singleton cycles are allowed. If $a_{n,k}$ counts alignments with $k$ cycles, then in $\mathbb Q[u][[z]]$,

$$\sum_{n,k\ge0}a_{n,k}u^k\frac{z^n}{n!}=\frac{1}{1-uL(z)},\qquad L(z)=\log\frac{1}{1-z}.$$

The empty list occurs at $(n,k)=(0,0)$, and $a_{n,k}=0$ if $k>n$.

## Depends on

- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)
- [Cycle construction on a labelled class](../labelled-symbolic-method/labelled-cycle-construction.md)
- [Formal logarithm of a series](../../../../../RingTheory/formal-power-series/formal-logarithm-of-a-series.md)

## Proof depends on

- [Exponential generating function for labelled cycles](../labelled-symbolic-method/labelled-cycle-egf.md)
- [Exponential generating function for labelled sequences of fixed length](../labelled-symbolic-method/labelled-sequence-fixed-length-egf.md)
- [Formal geometric series with zero constant coefficient](../../../../../RingTheory/formal-power-series/majorants-convergence-and-coefficient-bounds/formal-geometric-series.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.4.1, Eq. (35) and the definition of an alignment, p. 119](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.4.1, Note II.12 (restriction on cycle lengths and their number), p. 120](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Note III.13 (mean cycle count), p. 180](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Theorem III.2, pp. 175–176 (inherited exponential marks)](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.2.1, cycle construction, p. 103 (rotation convention)](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.4, Figure III.14, p. 181 (alignments by number of cycles)](https://ac.cs.princeton.edu/home/AC.pdf).
