# Mean-field risk of two-layer networks

Let the neuron feature `Φ` be jointly measurable
and let `D` be a probability measure on inputs and labels with finite label second moment. Then
the interaction kernel is symmetric; `y Φ(θ, x)` is `D`-integrable whenever the feature second
moment at `θ` is finite; and `Φ(θ, x) Φ(θ', x)` is `D`-integrable whenever the feature second
moments at both `θ` and `θ'` are finite. For every probability parameter measure `μ` with finite
integrated feature second moment, `μ` represents its mean-field network under the input
marginal; the squared residual, the potential, the interaction kernel on `μ ⊗ μ` and its inner
integral are integrable; and the risk is
`½ ∫ y² dD + ∫ V dμ + ½ ∫∫ U(θ, θ') dμ(θ') dμ(θ)`. The set of such measures is closed under
mixtures `t μ + (1 - t) ν` with `t ∈ [0, 1]`, and the risk is convex along them.

The abstract measurable parameter space includes measurable subsets of Euclidean space.
Joint measurability supplies the measurability required for integration and Fubini; the extended
nonnegative moments encode genuine finiteness.

Chizat and Bach supply the particle formulation in a Euclidean parameter domain. The arbitrary
measurable-space formulation and the explicit finite-moment hypotheses below are the formulation
used here.

## Sources

- S. Mei, A. Montanari and P.-M. Nguyen, *A mean field view of the landscape of two-layer neural networks*, PNAS 115(33) (2018), E7665–E7671, §2, https://doi.org/10.1073/pnas.1806579115; L. Chizat and F. Bach, *On the global convergence of gradient descent for over-parameterized models using optimal transport*, NeurIPS 31 (2018), §2, https://proceedings.neurips.cc/paper/2018/hash/a1afc58c6ca9540d057299ec3016d726-Abstract.html.
