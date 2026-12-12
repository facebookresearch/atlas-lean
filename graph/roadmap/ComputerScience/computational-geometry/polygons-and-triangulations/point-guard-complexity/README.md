# Complexity of the point-guard art gallery problem

Given a simple polygon with rational vertices and an integer $k$, deciding whether $k$ points can see the whole polygon is $\exists\mathbb{R}$-complete. The integer-vertex restriction is complete as well. In either case guards may lie anywhere in the closed polygon.

## Idea

The two reductions explain what completeness means here. In one direction, a finite set of visibility tests turns a guard placement into an existential formula. In the other, a guard's position on a segment represents a real variable, and the polygon enforces arithmetic relations between the variables. Thus guarding a polygon is polynomial-time equivalent to deciding whether a system of polynomial equations with integer coefficients has a real solution. Since $\mathrm{NP}\subseteq\exists\mathbb{R}$, the art gallery problem is not in NP unless the two classes coincide.

The construction also controls coordinates: for a prescribed real algebraic number $\alpha$, it can force an $x$-coordinate equal to $\alpha$ in every optimal guard set of a rational polygon. This is a different conclusion from integer-vertex completeness: scaling the polygon to clear denominators also scales the guard coordinate.

## Statements

- [The point-guard art gallery problem is $\exists\mathbb{R}$-complete](art-gallery-completeness.md)
- [The point-guard art gallery problem](point-guard-problem.md)
- [The existential theory of the reals as a decision problem](existential-theory-of-the-reals.md)
- [The complexity class $\exists\mathbb{R}$](existential-real-complexity.md)
- [Centroid witnesses for polygon visibility](visibility-witnesses.md)
- [The art gallery problem belongs to $\exists\mathbb{R}$](art-gallery-membership.md)
- [ETR-INV: addition and inversion on a bounded interval](etr-inv.md)
- [The arithmetic reductions from ETR to ETR-INV](bounded-arithmetic-reductions.md)
- [ETR-INV is $\exists\mathbb{R}$-complete](etr-inv-completeness.md)
- [The polygon gadgets for addition and inversion](guard-gadget-construction.md)
- [Reducing ETR-INV to guarding a simple polygon](etr-inv-to-guards.md)
- [Recovering ETR coordinates from a bounded system](etr-coordinate-recovery.md)
- [Reading a real solution from a guard set](guard-coordinate-encoding.md)
- [Forcing an algebraic coordinate in every optimal guard set](algebraic-guard-coordinate.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, abstract, §§1.1–1.3 and 5.14, Theorems 1 and 2. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), abstract, §§1.1–1.3 and 4.14, Theorems 1 and 2.
