# Endomorphisms of a finite-dimensional indecomposable module

Let $W$ be a finite-dimensional indecomposable left module over a unital associative algebra $A$ over an algebraically closed field. Here $W$ is nonzero and cannot be expressed as a direct sum of two nonzero $A$-submodules. Each $A$-linear endomorphism of $W$ is either invertible or nilpotent. A finite sum of nilpotent $A$-linear endomorphisms of $W$ is again nilpotent; nilpotent means that a positive power of the endomorphism is zero.

## Depends on

- [Indecomposable modules](../../../../GroupTheory/group-rings/projective-modules-over-group-rings/is-indecomposable.md)
- [Finite-dimensional vector space](../../../../LinearAlgebra/bases-and-dimension/bases-and-coordinates/dimension/finite-dimensional.md)
- [Submodule](../../submodule.md)
- [Linear map](../../linear-map.md)

## Expansion

- Prove that for every $A$-linear endomorphism $\theta \colon W \to W$ of a finite-dimensional left $A$-module $W$ over an algebraically closed field, the generalized eigenspaces of $\theta$ are $A$-submodules of $W$ and $W$ is their direct sum (stated without proof in Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(i), p. 55).
- Prove that every $A$-linear endomorphism $\theta \colon W \to W$ of the finite-dimensional indecomposable $A$-module $W$ has only one eigenvalue $\lambda$ (Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(i), p. 55).
- Prove that if a linear endomorphism $\theta$ of a nonzero finite-dimensional vector space over an algebraically closed field has only a single eigenvalue $\lambda$, then $\theta$ is nilpotent when $\lambda = 0$ and invertible when $\lambda \ne 0$ (stated without proof in Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(i), p. 55).
- Prove that if $\theta \colon W \to W$ is an invertible $A$-linear endomorphism and $\theta_i \colon W \to W$ is a nilpotent $A$-linear endomorphism, then $\theta^{-1}\theta_i$ is not invertible (stated without proof in Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(ii), p. 55).
- Prove that if $\psi \colon W \to W$ is a nilpotent $A$-linear endomorphism of $W$, then $\mathrm{id}_W - \psi$ is invertible (used without proof in Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(ii), p. 55).
- Prove that if $\theta = \theta_1 + \cdots + \theta_n$ is invertible with each $\theta_i$ nilpotent on an indecomposable module $W$ whose every non-invertible $A$-linear endomorphism is nilpotent, then $\mathrm{id}_W - \theta^{-1}\theta_n = \theta^{-1}\theta_1 + \cdots + \theta^{-1}\theta_{n-1}$ expresses an invertible endomorphism as a sum of $n - 1$ nilpotent $A$-linear endomorphisms (Etingof et al., 2024, Section 3.8, proof of Lemma 3.8.2(ii), p. 55).

Proof prerequisite to attach: decomposition into generalized eigenspaces of a module endomorphism over an algebraically closed field (§3.8, proof of Lemma 3.8.2, p. 55).

## Sources

Source: P. Etingof et al., [*Introduction to representation theory*](https://math.mit.edu/~etingof/reprbook.pdf), Student Mathematical Library 59, §2.3, Definition 2.3.8, p. 11; §3.8, Lemma 3.8.2, pp. 54–55. (not read; unverified)

- Authors' PDF (<https://math.mit.edu/~etingof/reprbook.pdf>, June 3, 2024, SHA-256 `ff004d17471bbd344f6c33e6fb9964d49affbf5f111d65167935d7087ece1443`), read; published as P. Etingof, O. Golberg, S. Hensel, T. Liu, A. Schwendner, D. Vaintrob, and E. Yudovina, *Introduction to Representation Theory*, Student Mathematical Library 59, AMS, 2011.
