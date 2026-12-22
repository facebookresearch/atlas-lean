# Tropicalization map from Berkovich analytification

A closed immersion $\iota : X \hookrightarrow T = \mathbb{G}_{m,K}^n$ (or into a toric variety $Y_\Sigma$) induces a continuous, proper tropicalization map $\operatorname{trop}_\iota : X^{\mathrm{an}} \to N_{\mathbb{R}}$ sending a seminorm $x$ to $u \mapsto -\log|\iota^*(x^u)|_x$.

Let $(K, |\cdot|)$ be a complete non-Archimedean valued field (including the trivially valued case), let $T = \operatorname{Spec} K[M] \cong \mathbb{G}_{m,K}^n$ be a split algebraic torus with character lattice $M \cong \mathbb{Z}^n$ and cocharacter space $N_{\mathbb{R}} = \operatorname{Hom}(M, \mathbb{R}) \cong \mathbb{R}^n$, and let $\iota : X \hookrightarrow T$ be a closed immersion of a $K$-scheme of finite type.

The **Berkovich tropicalization map** $\operatorname{trop}_\iota : X^{\mathrm{an}} \to N_{\mathbb{R}}$ sends each point $x \in X^{\mathrm{an}}$ (a multiplicative seminorm $|\cdot|_x$ on $K[X]$ extending $|\cdot|$ on $K$) to the linear functional

$$\operatorname{trop}_\iota(x)(u) = -\log|\iota^*(x^u)|_x \qquad (u \in M),$$

which is well-defined because $\iota^*(x^u)$ is invertible on $X$ so $|\iota^*(x^u)|_x > 0$. More generally, for a closed immersion $\iota : X \hookrightarrow Y_\Sigma$ into a normal toric variety $Y_\Sigma$ associated to a fan $\Sigma$ in $N_{\mathbb{R}}$, the same formula on each affine toric chart $U_\sigma = \operatorname{Spec} K[S_\sigma]$ defines a continuous proper map $\operatorname{trop}_\iota : X^{\mathrm{an}} \to N(\Sigma)$ into Kajiwara–Payne's extended tropicalization space $N(\Sigma) = \bigsqcup_{\sigma \in \Sigma} N_{\mathbb{R}} / \operatorname{span}(\sigma)$, whose image is denoted $\operatorname{Trop}(X, \iota)$.

## Depends on

- [Berkovich analytification of a scheme of locally finite type](../affinoid-algebras-and-berkovich-spaces/berkovich-spaces/berkovich-analytification-of-schemes.md)
- [Tropicalization of an ideal of Laurent polynomials](../../varieties-and-projective-geometry/tropical-varieties/tropical-variety.md)

## Proof depends on

None.

## Sources

- Sam Payne, *Analytification is the limit of all tropicalizations*, Mathematical Research Letters 16 (2009), no. 3, 543–556 ([doi:10.4310/MRL.2009.v16.n3.a13](https://doi.org/10.4310/MRL.2009.v16.n3.a13)), Sections 2–3, pp. 545–549.
- Walter Gubler, *A Guide to Tropicalizations*, in *Algebraic and Combinatorial Aspects of Tropical Geometry*, Contemporary Mathematics 589, American Mathematical Society, 2013, pp. 125–189 ([doi:10.1090/conm/589/11745](https://doi.org/10.1090/conm/589/11745)), Section 4, pp. 136–140.
