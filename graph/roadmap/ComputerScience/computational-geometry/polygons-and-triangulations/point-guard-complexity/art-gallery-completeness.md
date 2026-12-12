# The point-guard art gallery problem is $\exists\mathbb{R}$-complete

The art gallery decision problem for simple polygons with rational vertex coordinates is $\exists\mathbb{R}$-complete under polynomial-time many-one reductions. It remains complete when every polygon vertex must have integer coordinates. In both problems the question is whether the entire closed polygon can be guarded by the prescribed number of points, with no restriction on the coordinates of those points.

## Proof idea

Membership is given by an existential formula for guarding the polygon. For hardness, reduce ETR-INV to a polygon with rational vertices. To get integer vertices, the authors scale the polygon by the product of all vertex-coordinate denominators. This product has polynomial bit length; the scaling preserves which guard sets cover the polygon.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)
- [The complexity class $\exists\mathbb{R}$](existential-real-complexity.md)

## Proof depends on

- [The art gallery problem belongs to $\exists\mathbb{R}$](art-gallery-membership.md)
- [ETR-INV is $\exists\mathbb{R}$-complete](etr-inv-completeness.md)
- [Reducing ETR-INV to guarding a simple polygon](etr-inv-to-guards.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 1 (§1.3) and its proof (§5.14). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 1 (§1.3) and its proof (§4.14).
