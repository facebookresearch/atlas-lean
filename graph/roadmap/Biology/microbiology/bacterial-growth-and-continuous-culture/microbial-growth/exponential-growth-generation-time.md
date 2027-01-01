# Consequences of exponential growth with a generation time

In a continuous
population-size or density model, let `I ⊆ ℝ` be a set of real times (an interval in the continuous-culture model), `t₀ ∈ I` a reference
time, `N₀ > 0` the initial value and `g > 0`, and suppose `N t = N₀ * 2 ^ ((t - t₀) / g)` for
every `t ∈ I` (exponential growth with generation time `g`). Then `N t₀ = N₀`;
`N (t + g) = 2 * N t` whenever `t ∈ I` and `t + g ∈ I`; and `N (t₀ + k * g) = N₀ * 2 ^ k` for
every natural number `k` with `t₀ + k * g ∈ I`. At each `t ∈ I` the real number of generations
`n = (t - t₀) / g` equals `Real.logb 2 (N t / N₀)`, and `g = (t - t₀) / n` when `t₀ < t`.

## Sources

- N. Parker, M. Schneegurt, A.-H. Thi Tu, P. Lister and B. M. Forster, *Microbiology*, OpenStax (2016), Section 9.1, "Generation Time" and "The Log Phase", https://openstax.org/books/microbiology/pages/9-1-how-microbes-grow. The continuous formula interpolates the source's discrete law with an arbitrary reference time. It models balanced exponential growth under fixed conditions; observed integer cell counts need not vary continuously, and other culture phases are outside this model.

The pointwise identities hold on any subset `I ⊆ ℝ` containing `t₀`, without assuming `I` is a nondegenerate interval.
