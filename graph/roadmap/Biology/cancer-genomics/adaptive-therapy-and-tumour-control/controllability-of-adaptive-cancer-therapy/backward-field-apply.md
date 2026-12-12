# The four backward equations

For any parameters and any vector `F`, the right-hand side
of the backward equations at the four types is

* `d₀₀ + b₀₀ (1 - u) F₀₀² + b₀₀ u F₀₀ F₁₀ + v F₀₁ - (d₀₀ + b₀₀ + v) F₀₀` at `(0, 0)`,
* `d₀₁ + b₀₁ (1 - u) F₀₁² + b₀₁ u F₀₁ F₁₁ + v F₀₀ - (d₀₁ + b₀₁ + v) F₀₁` at `(0, 1)`,
* `d₁₀ + b₁₀ F₁₀² + v F₁₁ - (d₁₀ + b₁₀ + v) F₁₀` at `(1, 0)`,
* `d₁₁ + b₁₁ F₁₁² + v F₁₀ - (d₁₁ + b₁₁ + v) F₁₁` at `(1, 1)`,

where `F_{ij}` is written `Fᵢⱼ`, `b_{ij}` is `bᵢⱼ` and `d_{ij}` is `dᵢⱼ`.

## Sources

- F. Fu, M. A. Nowak, S. Bonhoeffer, *Spatial heterogeneity in drug concentrations can facilitate the emergence of resistance to cancer therapy*, PLoS Comput. Biol. 11(3) (2015), e1004142, Materials and Methods, "Generating function approach", Eq. (4).
