# Bleher–Sinai and Collet–Eckmann hierarchical RG fixed-point theorem

For Dyson's hierarchical RG recursion $\mathcal{R}_c$, the Gaussian fixed point is stable for $\sqrt{2} < c < 2$ ($d > 4$), while for $c = \sqrt{2} - \varepsilon$ ($\varepsilon > 0$ small, $d = 4 - O(\varepsilon)$) a nontrivial non-Gaussian fixed point bifurcates with rigorous non-mean-field critical scaling.

Consider the Dyson hierarchical renormalization-group operator $\mathcal{R}_c$ on even, rapidly decaying probability densities on $\mathbb{R}$, parameterized by $c \in (1, 2)$ (effective dimension $d = 2 / (1 - \log_2 c)$, so $c > \sqrt{2} \iff d > 4$ and $c < \sqrt{2} \iff d < 4$).

**Theorem (Bleher–Sinai, 1973–1975; Collet–Eckmann, 1978).**

1. (Gaussian fixed point for all $c \in (1, 2)$.) For every $c \in (1, 2)$ and $\beta > 0$, the centered Gaussian density $g^*(x) = \sqrt{a_0 / \pi}\, e^{-a_0 x^2}$ with $a_0 = \beta c / (2(2 - c))$ is a fixed point of $\mathcal{R}_c$. Its linearized operator $D\mathcal{R}_c(g^*)$ on even Hermite polynomials $H_{2k}$ (orthogonal with respect to the Gaussian weight of variance $v = c / (4 a_0 (c - 1))$) has exact eigenvalues

$$
\lambda_{2k}(c) = 2\, c^{-k}
\qquad (k = 1, 2, 3, \dots).
$$

2. (Mean-field Gaussian regime, $\sqrt{2} < c < 2$, i.e. $d > 4$.) Here $\lambda_2 = 2/c > 1$ is the unique expanding even eigenvalue while $\lambda_4 = 2/c^2 < 1$ is strictly contracting. Near criticality, the normalized block-spin sum converges to a Gaussian limit law with mean-field exponents.

3. (Nontrivial Wilson–Fisher-type fixed point, $c = \sqrt{2} - \varepsilon$ with $\varepsilon > 0$ small, i.e. $d = 4 - O(\varepsilon) < 4$.) At $c = \sqrt{2}$, $\lambda_4 = 1$ crosses marginality and becomes relevant ($\lambda_4 > 1$) for $c < \sqrt{2}$. For sufficiently small $\varepsilon > 0$, there exists a nontrivial non-Gaussian fixed point $f^*_\varepsilon = \mathcal{R}_{\sqrt{2}-\varepsilon}(f^*_\varepsilon)$ bifurcating from $g^*$ with a single expanding even eigenvalue $\lambda_2(\varepsilon) > 1$ and strictly contracting spectrum on the codimension-one critical manifold, yielding rigorous non-Gaussian critical scaling limits.

## Depends on

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): Dyson hierarchical spin model and exact recursion $\mathcal{R}_c$
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): linearized RG spectrum and relevant/irrelevant classification

## Proof depends on

- [Dyson's hierarchical spin model and exact block-spin recursion](dyson-hierarchical-spin-model.md): action of $\mathcal{R}_c$ on Gaussian and Hermite-polynomial perturbations
- [Linearized RG operator, scaling dimensions, and Widom scaling](linearized-rg-and-scaling-dimensions.md): stable-manifold and bifurcation analysis around $g^*$

## Expansion

Expand into: (1) explicit diagonalization of $D\mathcal{R}_c(g^*)$ in the even Hermite basis (variance $v = c/(4a_0(c-1))$) showing $\lambda_{2k} = 2 c^{-k}$; (2) Banach-space contraction proof of Gaussian critical-point convergence for $\sqrt{2} < c < 2$; (3) Lyapunov–Schmidt / center-manifold bifurcation at $c = \sqrt{2}$ in weighted $L^2$ / analytic function spaces constructing $f^*_\varepsilon$ for $c = \sqrt{2} - \varepsilon$ to order $\varepsilon$ and proving hyperbolicity of $D\mathcal{R}_{\sqrt{2}-\varepsilon}(f^*_\varepsilon)$.

## Sources

- P. M. Bleher and Ya. G. Sinai, "Investigation of the critical point in models of the type of Dyson's hierarchical models", *Communications in Mathematical Physics* 33 (1973), 23–42, [doi:10.1007/BF01645604](https://doi.org/10.1007/BF01645604); "Critical indices for Dyson's asymptotically-hierarchical models", 45 (1975), 247–278, [doi:10.1007/BF01608331](https://doi.org/10.1007/BF01608331).
- P. Collet and J.-P. Eckmann, *A Renormalization Group Analysis of the Hierarchical Model in Statistical Mechanics*, Lecture Notes in Physics 74, Springer, 1978, Chapter 4, [doi:10.1007/BFb0012640](https://doi.org/10.1007/BFb0012640).
