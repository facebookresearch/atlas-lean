# Dihedral automorphic induction from quadratic extensions to GL₂

For a quadratic extension $E/K$ of number fields and an idele class character $\theta$ of $E$, automorphic induction constructs an automorphic representation $\mathrm{AI}_{E/K}(\theta)$ of $\mathrm{GL}_2(\mathbb{A}_K)$ with $L(s, \mathrm{AI}_{E/K}(\theta)) = L(s, \theta)$.

Let $E/K$ be a quadratic extension of number fields with nontrivial Galois automorphism $\sigma \in \mathrm{Gal}(E/K)$ and quadratic idele class character $\eta_{E/K}$ on $K^\times \backslash \mathbb{A}_K^\times$ associated to $E/K$ by global class field theory. Let $\theta$ on $E^\times \backslash \mathbb{A}_E^\times$ be a continuous idele class quasicharacter of $E$, and let $\theta^\sigma(x) = \theta(\sigma(x))$ be its Galois conjugate.

**Theorem (Dihedral automorphic induction for $\mathrm{GL}_2$: Hecke, Jacquet–Langlands, Labesse–Langlands).**

1. **Existence.** There exists an automorphic representation $\pi = \mathrm{AI}_{E/K}(\theta)$ of $\mathrm{GL}_2(\mathbb{A}_K)$ with $L(s, \pi) = L(s, \theta)$ (Langlands, *Problems*, the example after Question 5).
2. **Characterization of dihedral representations.** A cuspidal automorphic representation $\pi$ of $\mathrm{GL}_2(\mathbb{A}_K)$ satisfies $\pi \cong \pi \otimes \eta_{E/K}$ if and only if $\pi \cong \mathrm{AI}_{E/K}(\theta)$ for some idele class character $\theta$ of $E$ with $\theta \ne \theta^\sigma$ (Gelbart–Jacquet, Remark 9.9).

## Expansion

The following refinements are stated in Jacquet–Langlands (LNM 114) and Labesse–Langlands (1979) but are not settled by a source checked at review, so they are kept out of the statement:

1. **Uniqueness, central character, twisted $L$- and $\varepsilon$-identities and unramified parameters.** There exists a unique automorphic representation $\pi = \mathrm{AI}_{E/K}(\theta) = \bigotimes'_v \pi_v$ of $\mathrm{GL}_2(\mathbb{A}_K)$ with central character $\omega_\pi = \eta_{E/K} \cdot (\theta|_{\mathbb{A}_K^\times})$ such that for every continuous idele class character $\chi$ of $K$, the completed Godement–Jacquet $L$-function and root number satisfy

    $$L(s, \pi \otimes \chi) = L\bigl(s,\; \theta \cdot (\chi \circ \mathrm{Nm}_{E/K})\bigr), \qquad \varepsilon(s, \pi \otimes \chi) = \varepsilon\bigl(s,\; \theta \cdot (\chi \circ \mathrm{Nm}_{E/K})\bigr).$$

    At every finite place $v$ of $K$ unramified in $E$ where $\theta$ is unramified, if $v$ splits as $w_1 w_2$ in $E$ then $A_{\pi_v}$ has eigenvalues $\theta_{w_1}(\varpi_{w_1})$ and $\theta_{w_2}(\varpi_{w_2})$, while if $v$ is inert with unique place $w$ above $v$ then $A_{\pi_v}$ has characteristic polynomial $X^2 - \theta_w(\varpi_v)$.
2. **Cuspidality criterion.** $\mathrm{AI}_{E/K}(\theta)$ is **cuspidal** if and only if $\theta \ne \theta^\sigma$ (equivalently, $\theta$ does not factor through $\mathrm{Nm}_{E/K}$).
3. Classical realization: for $K = \mathbb{Q}$ and finite-order $\theta \ne \theta^\sigma$, $\mathrm{AI}_{E/\mathbb{Q}}(\theta)$ corresponds to a classical holomorphic weight-$1$ cusp form whenever $E$ is imaginary quadratic or when $E$ is real quadratic and $\theta$ has opposite signs at the two real places of $E$; when $E$ is real quadratic and the two archimedean components of $\theta$ agree, it corresponds to a Maass cusp form of Laplace eigenvalue $\lambda = 1/4$.

## Depends on

- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for proving automorphy of $\mathrm{AI}_{E/K}(\theta)$ from Hecke $L$-function twists
- [Godement–Jacquet global L-function and functional equation for GLₙ](godement-jacquet-global-l-function-and-functional-equation.md), for global $L$- and $\varepsilon$-functions on $\mathrm{GL}_2$
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for the general cyclic automorphic induction framework on $\mathrm{GL}_n$
- [Idele class characters](../../../NumberTheory/algebraic-number-theory/adeles-class-field-theory/hecke-characters/is-idele-class-char.md), for idele class characters $\theta$ and $\eta_{E/K}$

## Proof depends on

- [Jacquet–Langlands converse theorem for GL₂](jacquet-langlands-converse-theorem-gl2.md), for deducing cuspidality of $\mathrm{AI}_{E/K}(\theta)$ when $\theta \ne \theta^\sigma$ from Tate's functional equation for $\theta \cdot (\chi \circ \mathrm{Nm}_{E/K})$
- [Strong multiplicity one for GLₙ](../automorphic-representations-of-gl-n/strong-multiplicity-one-for-gl-n.md), for uniqueness of $\mathrm{AI}_{E/K}(\theta)$
- [Base change and automorphic induction for GLₙ](../automorphic-representations-of-gl-n/base-change-and-automorphic-induction-for-gl-n.md), for characterizing self-twist representations $\pi \cong \pi \otimes \eta_{E/K}$ via quadratic base change

## Sources

- R. P. Langlands, "Problems in the theory of automorphic forms", Lecture Notes in Math. 170, Springer, 1970, the example after Question 5 ([DOI](https://doi.org/10.1007/BFb0079065)).
- S. Gelbart and H. Jacquet, "A relation between automorphic representations of GL(2) and GL(3)", *Ann. Sci. École Norm. Sup.* (4) 11 (1978), 471–542, Remark 9.9 ([DOI](https://doi.org/10.24033/asens.1355)).
- H. Jacquet and R. P. Langlands, *Automorphic Forms on GL(2)*, Lecture Notes in Math. 114, Springer, 1970, Chapter II, §12, Theorem 12.1 ([DOI](https://doi.org/10.1007/BFb0058988)).
- J.-P. Labesse and R. P. Langlands, "L-indistinguishability for SL(2)", Canad. J. Math. 31 (1979), 726–785, §6 ([DOI](https://doi.org/10.4153/CJM-1979-070-3)).
