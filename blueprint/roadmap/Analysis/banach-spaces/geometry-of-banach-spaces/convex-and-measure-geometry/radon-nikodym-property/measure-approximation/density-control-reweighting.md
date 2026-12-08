# Transfer a Bochner density across scalar Radon–Nikodym control

Let \(\mu\) and \(\nu\) be measures on the same measurable space. Suppose \(\nu\) is \(\sigma\)-finite, has a Lebesgue decomposition relative to \(\mu\), and is absolutely continuous with respect to \(\mu\). Let \(E\) be a real normed space and \(f\) integrable with respect to \(\nu\). Writing \(D_\lambda(g)\) for the vector measure with Bochner density \(g\) relative to \(\lambda\), one has \(D_\mu\bigl((d\nu/d\mu)_{\mathbb R}\,f\bigr)=D_\nu(f)\). The subscript \(\mathbb R\) denotes the real conversion of the canonical extended nonnegative Radon–Nikodym derivative, which sends \(\infty\) to zero.

## Sources

- G. Pisier, Martingales in Banach Spaces (in connection with Type and Cotype), IHP course 2–8 February 2011, fixed lecture version 9 February 2011. [Source edition](https://webusers.imj-prg.fr/~gilles.pisier/ihp-pisier.pdf). Theorem 2.3 normalization; native withDensity-rnDeriv composition
- The mathlib Community, *mathlib4* at revision `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`: [MeasureTheory.withDensityᵥ_rnDeriv_smul](https://github.com/leanprover-community/mathlib4/blob/fc4f59e577feb1a4956671bc04ac18aaaf8cd842/Mathlib/MeasureTheory/VectorMeasure/Decomposition/RadonNikodym.lean#L57).
