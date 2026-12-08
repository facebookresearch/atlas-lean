# Linear determinacy for cooperative reaction–diffusion systems

For smooth
cooperative kinetics with equilibria `0` and `β ≫ 0` and no intermediate strongly positive
equilibrium, positive diagonal diffusion, and Frobenius spectral data, assume (I): the first
principal eigenvalue at zero is positive and its first-block full-system eigenvector is
strongly positive. There exist slowest and fastest spreading speeds, ordered and bounded
below by the first linear speed and the maximum linear speed, respectively. They characterize
all admissible bounded classical solutions. If (II) the first variational infimum is attained
at a positive mode parameter and its eigenvalue strictly dominates the other blocks there,
and (III) the reaction lies below its linearization along the corresponding positive
eigenvector ray, both spreading speeds equal the maximum linear speed and the first
variational infimum.

Smoothness means `C∞`, encoded by `ContDiff ℝ ∞ f` with the `ContDiff` scope.
The finite nonempty species and block sets are indexed by `Fin (n + 1)` and `Fin (k + 1)`.
The first block is indexed by `0`. Block eigenvectors are supplied in `IsFrobeniusData`;
`ζ₀` and the refinement's `ζ` are eigenvectors of the full mode matrix. The strict separation
`γ b 0 < γ 0 0` for later blocks in (I) excludes independent tied blocks; it identifies `ζ₀`
with the source's first-block eigenvector up to positive scaling, and with it (II) implies
strong positivity of the corresponding full-system eigenvector used in the refinement (neither
fact is proved here).
Vector limits are componentwise. The declaration's encoding of the source's setting uses bounded
classical solutions, continuous at time zero, in the invariant interval. “Sufficiently long” is
quantified by a length depending on the positive lower seed `η`, before quantifying over the
translated initial interval and solutions. Extended reals preserve possibly infinite block infima,
with the usual convention for infima over an empty interior.

## Sources

- H. F. Weinberger, M. A. Lewis and B. Li, "Analysis of linear determinacy for spread in cooperative models", Journal of Mathematical Biology 45 (2002), 183–218, https://doi.org/10.1007/s002850200145; V. Hrynkiv and S. Koshkin, "Invasion waves in the presence of a mutualist", Theorem 1 and equations (5)–(6) of the arXiv version, https://doi.org/10.48550/arXiv.1705.05474, published in Mathematical Methods in the Applied Sciences 37 (2014), 2185–2197, https://doi.org/10.1002/mma.2964.
