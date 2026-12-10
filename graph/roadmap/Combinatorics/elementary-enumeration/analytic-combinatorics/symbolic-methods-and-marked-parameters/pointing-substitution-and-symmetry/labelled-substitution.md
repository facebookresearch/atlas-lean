# Substitution into a labelled class

Let $X,Y$ be labelled classes, with no size-zero objects in $Y$. A size-$n$ composite consists of a standard outer object $x\in X_k$ and a set of $k$ weakly labelled components whose reductions lie in $Y$. The components have nonempty, pairwise disjoint label sets that partition $[n]$. Rank the components by the minima of their label sets, and assign the component of rank $i$ to slot $i$ of $x$. This assignment is unique even when distinct components have the same reduction. The outer labels index the slots only: the tag $x$ is retained, but adds neither size nor labels to the composite. If $k=0$, the component set is empty, $n=0$, and the chosen $x\in X_0$ is still part of the object.

## Depends on

- [Labelled combinatorial class](../labelled-symbolic-method/labelled-class.md)
- [Set construction on a labelled class](../labelled-symbolic-method/labelled-set-construction.md)
- [Order-preserving reduction of labels](../labelled-symbolic-method/label-reduction.md)

## Sources

- Philippe Flajolet and Robert Sedgewick, *Analytic Combinatorics*, 1st ed., Cambridge University Press, 2009, [§II.6.1, p. 136 (slot assignment by least labels); §II.2.1, pp. 100–103 (reduction, label partitions and sets)](https://ac.cs.princeton.edu/home/AC.pdf).
- [Authors’ errata to *Analytic Combinatorics*, printed pp. 136 and 87 (neutral outer tags)](https://ac.cs.princeton.edu/errata/).
