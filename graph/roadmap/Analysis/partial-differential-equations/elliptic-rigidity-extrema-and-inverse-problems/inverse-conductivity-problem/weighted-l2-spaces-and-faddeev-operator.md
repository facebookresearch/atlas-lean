# Weighted $L^2_\delta$ spaces and the conjugated Faddeev Laplacian

Conjugating the Laplacian by an exponential $e^{x \cdot \zeta}$ with complex null frequency $\zeta \cdot \zeta = 0$ yields the operator $L_\zeta = -\Delta - 2\zeta \cdot \nabla$, whose Fourier multiplier $(|\xi|^2 - 2i\zeta \cdot \xi)^{-1}$ defines Faddeev's fundamental solution on Agmon–Hörmander weighted $L^2_\delta$ spaces.

Let $d \ge 2$. For any real weight $\delta \in \mathbb{R}$, the **weighted Hilbert space** $L^2_\delta(\mathbb{R}^d)$ consists of measurable complex-valued functions $f$ on $\mathbb{R}^d$ with finite norm

$$
\|f\|_{L^2_\delta(\mathbb{R}^d)} := \left( \int_{\mathbb{R}^d} (1 + |x|^2)^\delta |f(x)|^2\, dx \right)^{1/2} < \infty.
$$

For any nonzero complex vector $\zeta \in \mathbb{C}^d$ satisfying the null condition $\zeta \cdot \zeta = \sum_{j=1}^d \zeta_j^2 = 0$ (equivalently $\operatorname{Re} \zeta \perp \operatorname{Im} \zeta$ and $|\operatorname{Re} \zeta| = |\operatorname{Im} \zeta| > 0$), the **conjugated Laplacian** is the constant-coefficient differential operator

$$
L_\zeta(\psi) := e^{-x \cdot \zeta} (-\Delta)\bigl(e^{x \cdot \zeta} \psi\bigr) = -\Delta \psi - 2 \zeta \cdot \nabla \psi.
$$

Under the Fourier transform convention $\widehat{f}(\xi) := \int_{\mathbb{R}^d} e^{-i x \cdot \xi} f(x)\, dx$ (so $\widehat{\partial_{x_j} \psi}(\xi) = i \xi_j \widehat{\psi}(\xi)$), the symbol of $L_\zeta$ is $p_\zeta(\xi) := |\xi|^2 - 2 i \zeta \cdot \xi$, which vanishes precisely on the codimension-two sphere $S_\zeta = \{\xi \in \mathbb{R}^d : |\xi + \operatorname{Im}\zeta|^2 = |\operatorname{Im}\zeta|^2,\ \xi \cdot \operatorname{Re}\zeta = 0\}$. Because $p_\zeta^{-1} \in L^1_{\mathrm{loc}}(\mathbb{R}^d)$ for $d \ge 2$, the **Faddeev inverse operator** $G_\zeta$ is defined on Schwartz functions $f \in \mathcal{S}(\mathbb{R}^d)$ by $\widehat{G_\zeta f}(\xi) := p_\zeta(\xi)^{-1} \widehat{f}(\xi)$.

## Depends on

None.

## Proof depends on

None.

## Sources

- J. Sylvester and G. Uhlmann, [*A global uniqueness theorem for an inverse boundary value problem*](https://doi.org/10.2307/1971291), Ann. of Math. 125(1) (1987), 153–169: Section 2.
- G. Uhlmann, [*Electrical impedance tomography and Calderón's problem*](https://doi.org/10.1088/0266-5611/25/12/123011), Inverse Problems 25(12) (2009), 123011: Section 3.1.
