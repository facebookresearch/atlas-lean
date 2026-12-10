# Given an Eisenstein basis, an eigenform is cuspidal or has Eisenstein eigenvalues

Let
`N ≥ 1`, `k ≥ 1`, `ε` a Dirichlet character mod `N`, and assume the decomposition of the forms of
type `(k, ε)` into cusp forms and coefficient sequences of Eisenstein type
(`EisensteinBasis k N ε`). Let `f` be a form of type `(k, ε)` on `Γ₀(N)` that is an eigenvector of
the Hecke operators `T_p`, `p ∤ N`, with eigenvalues `a_p`. Then `f` is a cusp form, or there are
Dirichlet characters `ψ`, `φ` with `ψ φ = ε` mod `N` such that `a_p = ψ(p) + φ(p) p^{k-1}` for every
prime `p ∤ N`.

The cuspidal and Eisenstein parts of `f` both satisfy the eigen-equations with the eigenvalues
`a_p`, the cusp forms of type `(k, ε)` being stable under the `T_p`
(`CuspForm.hasNebentypus_heckeT_and_qCoeff`) and the decomposition direct; so each nonzero part is
an eigenvector. If the Eisenstein part vanishes, `f` is its cuspidal part. Otherwise the Eisenstein
part, a nonzero combination of sequences satisfying the eigen-equations with eigenvalues
`ψ(p) + φ(p) p^{k-1}` (`EisensteinHecke.isHeckeRec_sigmaChar`), has the eigenvalues of one of them
(`JointEigenvectors.exists_eq_of_sum`).

## Sources

- P. Deligne and J.-P. Serre, *Formes modulaires de poids 1*, Ann. Sci. École Norm. Sup. (4) 7 (1974), 507–530, §1.9, p. 510, and Remarque 6.2, p. 521; W. Stein, *Modular Forms, a Computational Approach*, Graduate Studies in Mathematics 79, AMS (2007), §5.1, p. 83, and §5.3, Theorems 5.8–5.10, p. 88.
