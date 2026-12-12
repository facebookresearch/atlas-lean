# Forcing an algebraic coordinate in every optimal guard set

For every real algebraic number $\alpha$ there exists a simple polygon $P$ with rational vertex coordinates such that every minimum-cardinality guard set of $P$ contains at least one guard with $x$-coordinate equal to $\alpha$. Here $\alpha$ is algebraic if it is a root of a nonzero polynomial with integer coefficients.

## Proof idea

The authors isolate $\alpha$ among the roots of its polynomial by two rational endpoints. They encode this unique solution as a guard at $(c\alpha+d,0)$ in every guard set of minimum size. Here $c$ is the positive scale from the bounded arithmetic construction; placing the guard on its designated segment adds only a translation. Since $c\ne0$, the authors subtract $d$ from each vertex's $x$-coordinate and divide both coordinates by $c$. In the transformed polygon every optimal guard set has a guard at $(\alpha,0)$.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)

## Proof depends on

- [Recovering ETR coordinates from a bounded system](etr-coordinate-recovery.md): the arithmetic scale is positive, so division by it is defined.
- [Reading a real solution from a guard set](guard-coordinate-encoding.md)
- [Reducing ETR-INV to guarding a simple polygon](etr-inv-to-guards.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 2 (§1.3), its proof (§5.14), and the scaling substitution in §4, proof of Theorem 16. [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 2 (§1.3), its proof (§4.14), and §3, proof of Theorem 7.
