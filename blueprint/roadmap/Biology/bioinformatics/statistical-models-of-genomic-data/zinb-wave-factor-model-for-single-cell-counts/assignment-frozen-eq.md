# Assignment frozen eq

At `σ > 0` with all counts in the selected frozen batch row positive, the softmax weight of
cluster `k` is proportional to `exp (-2 * (1 - ⟪Y k, z⟫) / σ) * (e k / o k) ^ θ`. The exponent's
geometric numerator is minus the squared distance when `z` and `Y k` are unit vectors.
