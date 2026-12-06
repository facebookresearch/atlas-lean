# Trait Model

Trait-structured epidemic model data: a trait space `Ω` (a Borel subset of `ℝⁿ` with its
Borel `σ`-algebra and Euclidean metric, witnessed by an isometric embedding with Borel image),
a probability measure `Φ`, a population size `N`, an integrated infectivity kernel `k₀`, and a
next-generation operator `K₀` on `L¹(Φ)`. The source works on the space `𝒴` of bounded
measurable functions with the supremum norm and takes `R₀` as the spectral radius there; since
`k₀` is bounded, the kernel operator factors through `L∞(Φ)`, so that spectral radius equals
the Gelfand radius `generationGrowth K₀` on `L¹(Φ)` formalized here (the nonzero spectra of `AB`
and `BA` agree).
