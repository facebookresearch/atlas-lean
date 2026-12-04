# IsZero stage diagonals can be normalized to chosen zero

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. Let $A:\operatorname{Ar}[n]\to\mathcal C$ have zero objects on its diagonal, with every non-strict cofiber triple a cofibration sequence.

There are a source stage $B$, with $B_{ii}=0$ for every $i$, and a natural isomorphism $\varepsilon:B\cong A$. Away from diagonal objects the comparison is the identity; on the diagonal it is the canonical isomorphism between zero objects.

## Proof sketch

Replace each diagonal object by zero and retain the off-diagonal objects. For an interval object $x$, let $\varepsilon_x:B_x\cong A_x$ be the canonical zero-object isomorphism or the identity. For $u:x\to y$, define
$$B(u)=\varepsilon_y^{-1}\circ A(u)\circ\varepsilon_x.$$
The functor laws and a whole natural isomorphism follow from these formulas. Transport of stage conditions along that isomorphism preserves every cofiber triple. With the diagonal now equal to the chosen zero, its actual square is the source pushout square. This proves strict-stage membership. A chosen normalization inverse is not thereby asserted to commute strictly with every index collapse.

## Depends on

- [Categories with cofibrations and weak equivalences without gluing](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Zero-object diagonal stage conditions](../is-stage.md)

## Proof depends on

- [Stage conditions transported by a natural isomorphism](../../../../CategoryTheory/not-yet-classified/of-nat-iso.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Algebraic and Geometric Topology, Lecture Notes in Mathematics 1126, Springer (1985),318–419 — [§§1.1–1.3, pp320–329; source scan493493972df2e5943ebf21e6dae9abe5991aff04b7f50f55d05810fc84d3325e](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [II9.1/9.3; IV8.2–8.3.1](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- Atlas-Lean checked public33c2b3aa1045750e2982e2df076bc9cdf7923476 — [IsStage.of_natIso, complete public proof](https://github.com/facebookresearch/atlas-lean/blob/33c2b3aa1045750e2982e2df076bc9cdf7923476/MathlibExt/CategoryTheory/Waldhausen/SConstruction/StageIso.lean).
