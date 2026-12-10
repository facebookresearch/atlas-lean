# Embeddings of a countable field into an uncountable algebraically closed field differ by an automorphism

**Embeddings of a countable field into an uncountable algebraically closed field differ by an
automorphism.** Let `Ω` be an algebraically closed field of uncountable cardinality, such as `ℂ`,
`F` a countable field and `ι₁, ι₂ : F →+* Ω` two embeddings. Then there is a field automorphism `σ`
of `Ω` with `σ (ι₁ x) = ι₂ x` for every `x ∈ F`.

The proof is standard: a transcendence basis of `Ω` over each image of `F` has the cardinality of
`Ω`, the two polynomial rings over the images are isomorphic compatibly with `ι₂ ∘ ι₁⁻¹`, and `Ω`
is an algebraic closure of each (`IsAlgClosure.equivOfEquiv`).
