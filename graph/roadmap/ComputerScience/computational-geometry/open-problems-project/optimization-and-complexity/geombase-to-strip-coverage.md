# Reducing three-line collinearity to strip coverage

Given $n$ integer points on the lines $y=0,1,2$, consider the *GeomBase* problem: is there a nonhorizontal line through three of the points? On the real RAM, *GeomBase* reduces with $O(n\log n)$ additional time to deciding whether an axis-parallel rectangle is contained in the union of given planar strips. A strip is the region between two parallel lines. The reduction uses a constant number of instances with $O(n)$ strips each.

## Proof sketch

Gajentaan and Overmars encode the gaps between horizontal segments, rotate the segments to vertical, and apply point-line duality. A line missing the segments corresponds to a point outside the dual strips and halfplanes. In their bounding rectangle, each of the six halfplanes can be replaced by a strip. A point of the rectangle left uncovered corresponds to a separating line; the oracle answer is therefore used with the appropriate negation.

## Depends on

- [Reductions with a constant number of linear-size instances](linear-size-oracle-reductions.md).
- [GeomBase](../../../../TheoryOfComputation/fine-grained-complexity/subcubic-and-conditional-equivalences/3sum-hardness-of-collinearity-and-geombase.md) (the three-line decision problem, not a hardness hypothesis).

## Proof depends on

The horizontal-segment construction in the proof of Theorem 5.1 and the [point–line duality](../../arrangements-and-duality/point-line-duality-reverses-order-and-preserves-incidence.md) in the proof of Theorem 6.1 of Gajentaan and Overmars.

## Sources

- A. Gajentaan and M. H. Overmars, [On a class of $O(n^2)$ problems in computational geometry](https://doi.org/10.1016/0925-7721%2895%2900022-2), *Computational Geometry* 5 (1995), §3 (GeomBase), §5 (Theorem 5.1), and §6.1, pp. 173–174, Theorem 6.1.
