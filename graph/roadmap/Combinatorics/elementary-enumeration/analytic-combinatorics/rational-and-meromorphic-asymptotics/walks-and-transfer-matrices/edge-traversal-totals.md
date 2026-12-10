# Generating functions of transition-pair totals

Let $F(z)=(I-zG)^{-1}$ for a nonnegative weighted adjacency matrix $G$. Let $A_n$ be the sum, over length-$n$ walks from $a$ to $b$, of each walk's weight times the number of its $(s,t)$ steps. The statistic counts the ordered vertex pair, not a choice among parallel transitions aggregated in $G_{st}$. Then

$$\sum_{n\ge0}A_n z^n=zG_{st}F_{as}(z)F_{tb}(z).$$

It is also the derivative at $y=1$ of the $(a,b)$ resolvent entry with $G_{st}$ replaced by $yG_{st}$.

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [Walk series with additive marks](walk-series-with-additive-marks.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, profile marking, p. 340; §V.5.2, exact identities (94)–(95) and footnote 11, p. 347](https://ac.cs.princeton.edu/home/AC.pdf).
