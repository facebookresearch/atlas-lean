# Preimages under nonsingular maps preserve equality almost everywhere

Let $(X,\mu)$ and $(Y,\nu)$ be measure spaces. Suppose $f:X\to Y$ is [quasi-measure-preserving](preserving-the-null-set-condition.md): it agrees $\mu$-almost everywhere with a measurable map, and its pushforward of $\mu$ is absolutely continuous with respect to $\nu$.

Let $A,B\subseteq Y$. If $A$ and $B$ agree $\nu$-almost everywhere, then $f^{-1}(A)$ and $f^{-1}(B)$ agree $\mu$-almost everywhere. Here two sets agree almost everywhere when their symmetric difference has measure zero. The sets need not be measurable, and either may be empty.

## Sources

- Mathlib, [`MeasureTheory.QuasiMeasurePreserving.preimage_ae_eq`](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/Measure/QuasiMeasurePreserving.lean#L132-L134) in `Mathlib.MeasureTheory.Measure.QuasiMeasurePreserving`.
