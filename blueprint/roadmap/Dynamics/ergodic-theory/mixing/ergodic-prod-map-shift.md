# Ergodicity of the product of an ergodic map with a Bernoulli shift

Let `T : X → X` be
ergodic for a probability measure `μX` on `X`, and let `ν` be a probability measure on `A`. Then
`Prod.map T shift`, which applies `T` to the first coordinate and the left shift to the sequence in
the second, is ergodic for the product measure `μX ⊗ ν^ℕ`, where
`ν^ℕ = Measure.infinitePi (fun _ ↦ ν)`.

## Sources

- derived here, by Kolmogorov's zero-one law applied to the sections of an invariant set.
