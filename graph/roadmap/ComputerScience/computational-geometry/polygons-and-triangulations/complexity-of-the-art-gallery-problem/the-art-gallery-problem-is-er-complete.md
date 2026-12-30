# The art gallery problem is $\exists\mathbb{R}$-complete

The [art gallery problem](the-art-gallery-problem.md) is [$\exists\mathbb{R}$-complete](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md): it belongs to $\exists\mathbb{R}$, and ETR, the problem of deciding the truth of existential sentences over the reals, reduces to it in polynomial time. The same holds for its restriction to instances whose polygon has all its corners at integer coordinates.

## Remarks

The source's claims beyond the statement above. The source presents the result as a polynomial-time equivalence: up to such reductions, guarding a polygon with a given number of points is exactly as hard as testing a system of integer-coefficient polynomial equations for a real solution. Since $\mathrm{NP} \subseteq \exists\mathbb{R}$, it deduces that the art gallery problem lies outside NP unless $\mathrm{NP} = \exists\mathbb{R}$, and that if $\mathrm{NP} \ne \exists\mathbb{R}$ then optimal guard sets cannot always be written down with polynomially many bits (abstract; §1.4, p. 6). The membership proof applies also to polygons with polygonal holes (§2, p. 8).

## Depends on

- [The art gallery problem](the-art-gallery-problem.md)
- [The problem ETR and the class $\exists\mathbb{R}$](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/existential-theory-of-the-reals-and-the-class-er.md)

## Proof depends on

- [The art gallery problem belongs to $\exists\mathbb{R}$](the-art-gallery-problem-is-in-er.md)
- [ETR-INV is $\exists\mathbb{R}$-complete](../../../../TheoryOfComputation/completeness-other-classes/existential-theory-of-the-reals/etr-inv-is-er-complete.md)
- [ETR-INV reduces to the art gallery problem](reduction-from-etr-inv-to-the-art-gallery-problem.md)
- [Transitivity of polynomial-time many-one reductions](../../../../TheoryOfComputation/np-completeness/satisfiability/boolean-satisfiability-optimization-and-non-tautology/3-satisfiability/poly-many-one-red-trans.md)

## Sources

- M. Abrahamsen, A. Adamaszek and T. Miltzow, *The art gallery problem is $\exists\mathbb{R}$-complete*, Journal of the ACM 69(1) (2022), 1–70, doi:[10.1145/3486220](https://doi.org/10.1145/3486220) (not read; unverified), and in Proceedings of the 50th Annual ACM SIGACT Symposium on Theory of Computing (STOC 2018), 65–73, doi:[10.1145/3188745.3188868](https://doi.org/10.1145/3188745.3188868) (not read; unverified); read in the full version arXiv:1704.06969v4, whose numbering and pages are used: Theorem 1, p. 5, and its proof, p. 57, from Theorem 4, Theorem 7 and Theorem 45. <https://arxiv.org/abs/1704.06969v4>
