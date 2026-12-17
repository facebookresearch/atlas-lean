# Irving–Leather: counting stable matchings is #P-complete

Every stable marriage instance with complete strict preferences has a stable matching and one can be found efficiently, but counting the stable matchings of an instance is #P-complete.

**Theorem (Irving and Leather, 1986).** An instance of size $n$ of the stable marriage problem consists of $n$ men and $n$ women, each ranking all members of the opposite sex in a strict order. A stable matching is a perfect matching between men and women such that no man and woman who are not partners both prefer each other to their partners. The counting problem takes an instance and outputs the number of its stable matchings. This problem is #P-complete: it lies in #P, since a candidate perfect matching can be checked for stability in polynomial time, and every function in #P reduces to it by a polynomial-time Turing reduction. Consequently it cannot be solved in polynomial time unless $\mathrm{P}=\mathrm{NP}$.

## Expansion

The stable matchings of an instance form a distributive lattice, and they correspond bijectively to the closed (downward-closed) subsets of the rotation poset: a stable matching corresponds to the set of rotations eliminated on the way from the man-optimal stable matching to it. Closed subsets of a finite poset correspond bijectively to its antichains, through the antichain of maximal elements. Hardness transfers the #P-completeness of counting antichains of a partially ordered set (Provan and Ball): from a poset one constructs in polynomial time a stable marriage instance whose rotation poset is that poset, so that its stable matchings are counted by the antichains. Membership in #P is the polynomial-time stability check.

Key unstated prerequisites needed before this node is ready for formalization:

- the class #P and polynomial-time Turing reductions between counting problems
- #P-completeness of counting antichains (equivalently downsets) of a finite poset
- rotations, the rotation poset, and the bijection between stable matchings and closed sets of rotations
- a polynomial-time construction realizing a given finite poset as the rotation poset of a stable marriage instance

## Depends on

- [Stable matchings of a marriage market](stable-matching.md)

## Proof depends on

- [Stable matchings of a marriage market](stable-matching.md)
- [Stable Matching distributive](stable-matching-distributive.md)

## Sources

- Robert W. Irving and Paul Leather, "The complexity of counting stable marriages", SIAM Journal on Computing 15(3), 1986, pp. 655–667, [https://doi.org/10.1137/0215048](https://doi.org/10.1137/0215048) (main theorem, stated in the abstract).
