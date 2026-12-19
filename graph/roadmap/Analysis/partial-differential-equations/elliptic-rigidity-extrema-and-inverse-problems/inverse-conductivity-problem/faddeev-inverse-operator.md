# Faddeev inverse operator

Faddeev's fundamental solution inverts the conjugated Laplacian $L_\zeta$ for a complex null frequency $\zeta$. It is defined by dividing by the Fourier symbol of $L_\zeta$. This page defines that operator on Schwartz functions.

Let $d \ge 2$. Let $\zeta \in \mathbb{C}^d$ be nonzero with $\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$. Let $L_\zeta(\psi) := -\Delta \psi - 2 \zeta \cdot \nabla \psi$ be the conjugated Laplacian. Use the Fourier transform convention $\widehat{f}(\xi) := \int_{\mathbb{R}^d} e^{-i x \cdot \xi} f(x)\, dx$, so that the symbol of $L_\zeta$ is $p_\zeta(\xi) := |\xi|^2 - 2 i \zeta \cdot \xi$, with $\zeta \cdot \xi = \sum_{j=1}^d \zeta_j \xi_j$. Then $p_\zeta^{-1} \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$. $\mathcal{S}(\mathbb{R}^d)$ denotes the Schwartz space of rapidly decreasing smooth functions on $\mathbb{R}^d$.

**Definition.** The **Faddeev inverse operator** $G_\zeta$ is defined on Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d)$ by $\widehat{G_\zeta f}(\xi) := p_\zeta(\xi)^{-1} \widehat{f}(\xi)$.

## Depends on

- [Conjugated Laplacian for a null frequency](conjugated-laplacian-for-a-null-frequency.md)
- [Inverse Faddeev symbol is locally integrable](inverse-faddeev-symbol-is-locally-integrable.md)

## Proof depends on

None.

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 2.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
