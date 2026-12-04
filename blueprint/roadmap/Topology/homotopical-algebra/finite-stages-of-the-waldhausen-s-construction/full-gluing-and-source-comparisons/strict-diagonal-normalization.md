# IsZero stage diagonals can be normalized to chosen zero

Let $\mathcal C$ be a small category with cofibrations and a chosen zero object. Let $A:\operatorname{Ar}[n]\to\mathcal C$ have zero objects on its diagonal, with every non-strict cofiber triple a cofibration sequence.

There are a source stage $B$, with $B_{ii}=0$ for every $i$, and a natural isomorphism $\varepsilon:B\cong A$. Away from diagonal objects the comparison is the identity; on the diagonal it is the canonical isomorphism between zero objects.

## Proof sketch

Replace each diagonal object by zero and retain the off-diagonal objects. For an interval object $x$, let $\varepsilon_x:B_x\cong A_x$ be the canonical zero-object isomorphism or the identity. For $u:x\to y$, define

$$B(u)=\varepsilon_y^{-1}\circ A(u)\circ\varepsilon_x.$$

The functor laws and a whole natural isomorphism follow from these formulas. Apply stage transport to the inverse of that natural isomorphism, preserving every cofiber triple. The existing actual-square pushout theorem identifies each square through the diagonal as a pushout. Since the normalized diagonal equals the chosen zero, this is the source cofiber square and proves strict-stage membership. A chosen normalization inverse is not thereby asserted to commute strictly with every index collapse.

## Depends on

- [Waldhausen categories without the gluing axiom](../../waldhausen-categories-and-cofibration-sequences/waldhausen-category-without-gluing.md)
- [Stages of degree $n$ of the S-construction](../is-stage.md)

## Proof depends on

- [Stage Iso](../../../../CategoryTheory/not-yet-classified/of-nat-iso.md)

- [The square through the diagonal is a pushout](../is-pushout-actual-square.md)

## Sources

- F. Waldhausen, Algebraic K-theory of spaces, Lecture Notes in Mathematics 1126, Springer (1985), pp. 318–419 — [Choice of quotients and exact equivalence, §1.1, pp. 323–324; strict diagonal convention, §1.3, p. 328](https://doi.org/10.1007/BFb0074449).
- C. A. Weibel, The K-book, Graduate Studies in Mathematics 145, AMS (2013) — [IV Definition 8.3 and its equivalence with the extension category](https://sites.math.rutgers.edu/~weibel/Kbook/Kbook.pdf).
- Atlas-Lean, public source at 33c2b3aa1045750e2982e2df076bc9cdf7923476 — [IsStage.of_natIso](https://github.com/facebookresearch/atlas-lean/blob/33c2b3aa1045750e2982e2df076bc9cdf7923476/MathlibExt/CategoryTheory/Waldhausen/SConstruction/StageIso.lean).
