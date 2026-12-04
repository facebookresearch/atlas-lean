# The finite Araki–Umegaki comparison

For positive definite density matrices ρ and σ on a finite-dimensional complex Hilbert
space, Araki D(φ_ρ||φ_σ) equals Tr(ρ(log ρ−log σ)). In Hilbert–Schmidt standard form,
Δ_{φ_ρ||φ_σ} = L_σ R_{ρ^{-1}}, the commuting left/right multiplication operator.

## Proof sketch

The natural-cone vector is √ρ, J is matrix adjoint, and the relative Tomita map sends
x√ρ to x*√σ. Compute the resulting relative modular operator. Since L_σ and R_{ρ^{-1}}
commute, its logarithm separates and the Hilbert–Schmidt expectation gives the trace
formula.

## Depends on

- [Araki relative entropy for faithful normal states](araki-relative-entropy.md)
- [Support inclusion and Umegaki relative entropy](umegaki-relative-entropy.md)

## Proof depends on

- [The relative pre-Tomita operator](../../../Analysis/operator-algebras/similarity-and-representation-problems/operator-spaces-and-von-neumann-algebras/modular-theory/tomita-modular-operators/tomita-operators-and-closures/relative-pre-tomita-operator.md)

## Sources

- Huzihiro Araki, Relative Entropy of States of von Neumann Algebras, Publications of RIMS 11 (1976), 809–833 — [checked edition](https://doi.org/10.2977/prims/1195191148), §1 equation (1.2), p.809, with the original reversed slot convention.
- Edward Witten, Notes on Some Entanglement Properties of Quantum Field Theory, Reviews of Modern Physics 90 (2018), 045003 — [checked edition](https://arxiv.org/abs/1803.04993), §4.1 equations (4.26)–(4.28), p.35; §4.3 equations (4.49)–(4.53), p.40.
