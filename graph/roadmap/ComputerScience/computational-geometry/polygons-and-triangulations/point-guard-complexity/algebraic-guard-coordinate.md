# Forcing an algebraic coordinate in every optimal guard set

For every real algebraic number $\alpha$ there exists a simple polygon $P$ with rational vertex coordinates such that every minimum-cardinality guard set of $P$ contains at least one guard with $x$-coordinate equal to $\alpha$. Here $\alpha$ is algebraic if it is a root of a nonzero polynomial with integer coefficients.

## Proof idea

The authors isolate $\alpha$ among the roots of its polynomial by two rational endpoints. They encode this unique solution as a guard coordinate $c\alpha+d$ at the minimum guard budget. Translating the polygon and rescaling by the inverse rational scale puts the required guard at $(\alpha,0)$.

## Depends on

- [The point-guard art gallery problem](point-guard-problem.md)

## Proof depends on

- [Reading a real solution from a guard set](guard-coordinate-encoding.md)
- [Reducing ETR-INV to guarding a simple polygon](etr-inv-to-guards.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, “The Art Gallery Problem is $\exists\mathbb{R}$-complete,” *Journal of the ACM* 69(1), Article 4, Theorem 2 (§1.3) and its proof (§5.14). [Published article](https://doi.org/10.1145/3486220); [arXiv:1704.06969v4](https://arxiv.org/abs/1704.06969v4), Theorem 2 (§1.3) and its proof (§4.14).
