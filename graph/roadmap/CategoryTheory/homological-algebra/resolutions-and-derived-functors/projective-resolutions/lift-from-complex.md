# Lift From Complex

Let `C` be abelian, let `K` be an `ℕ`-indexed chain complex with projective
terms, let `ε : K → Y[0]` be an augmentation, and let `Q` be a projective
resolution of `Z`. For `f : Y → Z`, define the chain map by
`ChainComplex.liftToAugmentedExact f K Q.complex ε Q.π hK Q.exact₀ Q.exact_succ`.
The resolution supplies the epimorphism `Q.π₀` and the exact augmentation and
successor rows; the construction uses these properties, not target-term
projectivity. No exactness of the source complex is assumed.
