# Optimal guard sets can require a guard at any real algebraic x-coordinate

For every real number $\alpha$ that is [algebraic](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md) over $\mathbb{Q}$ there is a polygon $P$, in the sense of [the art gallery problem](the-art-gallery-problem.md), whose corners all have rational coordinates, such that every optimal guard set of $P$ contains a guard whose $x$-coordinate is $\alpha$.

## Expansion

The instance of ETR-INV that isolates $\alpha$ has a page, listed under Proof depends on, and the correspondence between its solution and the optimal guard sets is on the page of the reduction to the art gallery problem. So no general reduction from ETR is needed here. It remains to expand the page of the reduction, and to compare the statement with Theorem 2 of the source.

## Remarks

The source's claims beyond the statement above. Applied to an equation such as $x^5 - x + 1 = 0$, which has real solutions but none expressible by radicals, the construction yields a polygon with rational corners none of whose optimal guard sets can be written with radicals. Candidate points obtained from the corners by repeatedly intersecting lines through two candidates have rational coordinates, and candidates obtained with curves of bounded algebraic degree have coordinates of bounded algebraic degree, so methods that pick the guards among such candidates fail, for some polygons, to find any optimal guard set (§1.3, p. 5).

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)
- [Algebraic element](../../../../FieldTheory/extensions-and-closure/algebraic-extensions-and-degree/algebraic-element-and-algebraic-extension.md)

## Proof depends on

- [An instance of ETR-INV with one solution at a given algebraic number](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/etr-inv-instance-with-one-algebraic-solution.md)
- [ETR-INV reduces to the art gallery problem](reduction-from-etr-inv-to-the-art-gallery-problem.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: Theorem 2, p. 5, and its proof, p. 58; Theorem 46, p. 57, derived there from Lemma 10, p. 15, and Theorem 45, p. 56; the consequences for radicals and for candidate sets, §1.3, p. 5. <https://arxiv.org/abs/1704.06969v4>
