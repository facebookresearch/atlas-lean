# Recovering occurrence counts from distinguished subsets

Let $A(z,u)$ be the exponential marked series of a labelled class, with $u$ counting every occurrence in a specified finite set of occurrences for each object. Let $D(z,v)$ count the same objects equipped with any subset of their occurrences, with $v$ counting the chosen ones. The size and labels are unchanged; empty subsets and subsets of overlapping occurrences are allowed. Then

$$D(z,v)=A(z,1+v),\qquad A(z,u)=D(z,u-1).$$

The substitutions act on the coefficient polynomials in the mark. In particular, $D(z,-1)=A(z,0)$ is the EGF of objects with no occurrences.

## Depends on

- [Labelled combinatorial class](../labelled-symbolic-method/labelled-class.md)
- [Exponential generating function of a marked class](../marked-generating-functions/exponential-marked-series.md)

## Proof depends on

- [Number of fixed-cardinality subsets](../../../../../SetTheory/finite-sets/card-powerset-card.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§III.7.4, symbolic inclusion–exclusion and Example III.25 (adjacent rises), pp. 208–209](https://ac.cs.princeton.edu/home/AC.pdf).
- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [Note III.31, subset selection and the Taylor identity, p. 201](https://ac.cs.princeton.edu/home/AC.pdf).
