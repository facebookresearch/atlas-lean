# Is Probability Measure with Density of Real

Let $g : \mathbb{R} \to \mathbb{R}$ satisfy $g(x) \ge 0$ for every $x$ and

$$
\int_{\mathbb{R}} g\,d\lambda = 1,
$$

where $\lambda$ is Lebesgue volume and the integral is the Bochner integral. Then the
measure with density $g$ with respect to $\lambda$ is a probability measure. In Lean this
measure is `volume.withDensity (ENNReal.ofReal ∘ g)`.

No separate integrability assumption is needed: Lean defines the Bochner integral with respect
to $\lambda$ to be zero for functions that are not integrable with respect to $\lambda$, so
normalization to $1$ forces $g$ to be integrable.
