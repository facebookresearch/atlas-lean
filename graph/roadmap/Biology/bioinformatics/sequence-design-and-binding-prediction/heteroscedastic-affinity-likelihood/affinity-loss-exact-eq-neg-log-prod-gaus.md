# The affinity loss is the Gaussian negative log-likelihood

On measured affinities `b i`
and positive predicted variances, the affinity loss is the negative log-likelihood of the training
set under the model, `-log ∏ᵢ 𝒩(b i; μ_θ(x i), σ²_θ(x i))`.
