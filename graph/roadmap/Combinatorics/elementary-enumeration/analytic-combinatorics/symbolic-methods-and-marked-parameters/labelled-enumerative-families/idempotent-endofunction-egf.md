# Generating function of idempotent endofunctions

Let $i_n$ count the maps $f:[n]\to[n]$ with $f(f(x))=f(x)$ for every $x$. In $\mathbb Q[[z]]$,

$$\sum_{n\ge0}i_n\frac{z^n}{n!}=\exp(ze^z).$$

The empty function gives $i_0=1$.

## Depends on

- [Exponential generating function of a labelled class](../labelled-symbolic-method/exponential-generating-function.md)
- [Exponential of a power series with zero constant coefficient](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/exp-of-constant-coeff-zero.md)

## Proof depends on

- [Exponential generating function for labelled sets](../labelled-symbolic-method/labelled-set-egf.md)
- [Product rule for exponential generating functions](../../../../../GraphTheory/directed-graphs/tournaments/tournaments-and-score-sequences/enumeration-by-circular-triads/egf-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.5.2, idempotent mappings and Figure II.13, p. 131](https://ac.cs.princeton.edu/home/AC.pdf).
