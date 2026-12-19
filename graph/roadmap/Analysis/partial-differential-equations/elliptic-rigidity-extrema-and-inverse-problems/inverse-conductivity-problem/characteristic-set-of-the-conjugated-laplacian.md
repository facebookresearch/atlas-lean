# Characteristic set of the conjugated Laplacian

This page asks where the Fourier symbol of the conjugated Laplacian $L_\zeta$ vanishes when $\zeta$ is a complex null frequency. That set is where the Fourier multiplier defining Faddeev's inverse is singular.

Let $d \ge 2$. Let $\zeta \in \mathbb{C}^d$ be nonzero with $\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$. Write $\zeta = \operatorname{Re} \zeta + i \operatorname{Im} \zeta$ with $\operatorname{Re} \zeta, \operatorname{Im} \zeta \in \mathbb{R}^d$, and $\zeta \cdot \xi = \sum_{j=1}^d \zeta_j \xi_j$ for $\xi \in \mathbb{R}^d$. Let $L_\zeta(\psi) := -\Delta \psi - 2 \zeta \cdot \nabla \psi$ be the conjugated Laplacian, where $\Delta = \sum_{j=1}^d \partial_{x_j}^2$ and $\zeta \cdot \nabla \psi = \sum_{j=1}^d \zeta_j \partial_{x_j} \psi$.

**Lemma.** Under the Fourier transform convention $\widehat{f}(\xi) := \int_{\mathbb{R}^d} e^{-i x \cdot \xi} f(x)\, dx$ (so $\widehat{\partial_{x_j} \psi}(\xi) = i \xi_j \widehat{\psi}(\xi)$), the symbol of $L_\zeta$ is $p_\zeta(\xi) := |\xi|^2 - 2 i \zeta \cdot \xi$, which vanishes precisely on the codimension-two sphere $S_\zeta = \{\xi \in \mathbb{R}^d : |\xi + \operatorname{Im}\zeta|^2 = |\operatorname{Im}\zeta|^2,\ \xi \cdot \operatorname{Re}\zeta = 0\}$.

## Depends on

- [Conjugated Laplacian for a null frequency](conjugated-laplacian-for-a-null-frequency.md)

## Proof depends on

None.

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 2.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
