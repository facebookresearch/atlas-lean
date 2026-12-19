# Rooted circuit generating function

Let $G$ be a weighted adjacency matrix on a finite vertex set $V$ and put $D(z)=\det(I-zG)$. Count positive-length closed walks with a chosen starting vertex and an ordered sequence of steps, without identifying rotations. Give a walk the product of its step weights. Summing over all starting vertices gives the formal length series

$$\operatorname{tr}((I-zG)^{-1})-|V|=-z\frac{D'(z)}{D(z)}.$$

## Depends on

- [Walk length generating functions](walk-length-resolvent.md)

## Proof depends on

- [Trace of a matrix power $A^n$, $n \ge 1$, as a sum over closed walks](../../../../../GraphTheory/algebraic-graph-theory/part-02/walks-and-powers-of-the-adjacency-matrix/trace-pow-eq-sum-prod-cyclic.md)
- [Derivative det eq trace adjugate mul](../../../../../LinearAlgebra/determinants-and-matrix-identities/derivatives-of-determinants/det-derivative/derivative-det-eq-trace-adjugate-mul.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, first edition, Cambridge University Press, 2009, [§V.5.1, rooted circuit convention, printed p. 336; Proposition V.6(ii), (81)–(83), printed pp. 337–338](https://ac.cs.princeton.edu/home/AC.pdf).
