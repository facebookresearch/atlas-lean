# Hierarchical Gaussian generative model for cortical predictive coding

For depth
`L ≥ 1`, positive layer dimensions, smooth parameterized top-down maps and symmetric positive
definite covariances `Σ`, the precisions `Πₗ = Σₗ⁻¹` are symmetric positive definite.
With `x₀ = y`, `jointDensity` is the prior `N(x_L; μp, Σ_L)` times the conditionals
`N(xₗ; gₗ₊₁(xₗ₊₁; θₗ₊₁), Σₗ)`. Its negative logarithm equals one half times the sum of the
prediction-error quadratic forms plus one half times the sum of the Gaussian log-determinant
normalizers. `layerPrediction` gives `x̂ₗ = gₗ₊₁(xₗ₊₁; θₗ₊₁)` below the top and `x̂_L = μp`.
Index `l : Fin L` corresponds to hierarchy level `ℓ = l.val + 1`; latent `x l` is the state
`x_{l.val + 1}` at that level.

The equality retains all normalization constants. The second sum is independent of the latent
state, so omitting it gives the energy up to constants independent of `x`.

## Sources

- R. P. N. Rao and D. H. Ballard, "Predictive coding in the visual cortex: a functional interpretation of some extra-classical receptive-field effects", Nature Neuroscience 2 (1999), 79–87, https://doi.org/10.1038/4580; K. Friston, "A theory of cortical responses", Philosophical Transactions of the Royal Society B 360 (2005), 815–836, §3(e), Eqs. (3.8)–(3.10), https://doi.org/10.1098/rstb.2005.1622; R. Bogacz, "A tutorial on the free-energy framework for modelling perception and learning", Journal of Mathematical Psychology 76 (2017), 198–211, https://doi.org/10.1016/j.jmp.2015.11.003. The source does not state the normalising constants.
