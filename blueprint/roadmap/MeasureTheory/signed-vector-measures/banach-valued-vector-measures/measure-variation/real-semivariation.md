# Real semivariation of a vector measure

For an \(E\)-valued vector measure \(m\) on a real normed space \(E\), its real semivariation on a measurable set \(A\) is \(\operatorname{sv}_m(A)=\sup_{\ell\in E^*,\ \lVert\ell\rVert\le1}\lvert\ell\circ m\rvert(A)\), where \(\lvert\ell\circ m\rvert\) is the total variation of the scalar measure. For a complex Banach space, take the continuous dual of the underlying real space.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Native semivariation definition and Diestel–Uhl convention
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.VectorMeasure.semivariation](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Variation/Semivariation.lean#L52).
