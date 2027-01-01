# Ordinary generating function of a finite-subset class

Let $c_j$ count the size-$j$ objects of $X$, and let $F(t)=\sum_{j\ge0}c_jt^j$. Assume $X$ has no size-zero objects. The finite-subset construction on such classes is admissible and has ordinary generating function

$$\prod_{j\ge1}(1+t^j)^{c_j}=\exp\!\left(\sum_{r\ge1}\frac{(-1)^{r-1}}{r}F(t^r)\right).$$

The product and sum are taken coefficient by coefficient; the exponential is formal over $\mathbb Q$.

## Depends on

- [Counting sequence of a combinatorial class](counting-sequence.md)
- [Admissible construction on combinatorial classes](admissible-construction.md)
- [Finite-subset construction for unlabelled classes](powerset-construction.md)

## Proof depends on

- [Counting series of the finite subsets of a finite class](finite-class-subset-series-product.md)
- [Exponential form of the finite-subset product](subset-product-exponential-form.md)
- [Finite subsets of a class and of its truncation at size m](finite-subset-class-truncation.md)
- [Coefficient of the exponential in a given degree](../../../../../RingTheory/formal-power-series/exponential-of-multivariate-formal-power-series/coeff-exp-of-constant-coeff-zero-degree.md), for the limit step: the coefficients of $\exp(w)$ up to degree $m$ depend only on the coefficients of $w$ up to degree $m$

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Theorem I.1, proof, "Powerset construction", pp. 28–29 (the finite case, then the extension to an infinite class by truncation and a limit in the sense of formal convergence, Appendix A.5, p. 730)](https://ac.cs.princeton.edu/home/AC.pdf), read in the authors' PDF dated 2008-10-03.
