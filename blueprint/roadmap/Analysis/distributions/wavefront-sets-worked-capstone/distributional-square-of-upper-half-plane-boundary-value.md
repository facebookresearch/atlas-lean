# Well-defined distributional product $u_+ \cdot u_+ = (x + i0)^{-2}$

Because the one-sided cone $\mathrm{WF}(u_+) = \{(0, \xi) : \xi > 0\}$ is closed under positive addition and avoids opposite covectors, Hörmander's wavefront multiplication criterion guarantees that $u_+ \cdot u_+ = (x + i0)^{-2}$ is a canonical distribution on $\mathbb{R}$ equal to $-\partial_x u_+$.

**Verification of Hörmander's criterion.** Computing the fiberwise Minkowski sum gives

$$
\mathrm{WF}(u_+) + \mathrm{WF}(u_+) = \{(0, \xi + \eta) : \xi > 0,\ \eta > 0\} = \{(0, \zeta) : \zeta > 0\},
$$

which is disjoint from the zero section $\mathbb{R} \times \{0\}$. Hence Hörmander's theorem defines the canonical product $u_+ \cdot u_+ = \Delta^*(u_+ \otimes u_+)$ in $\mathcal{D}'(\mathbb{R})$ with $\mathrm{WF}(u_+ \cdot u_+) \subseteq \{(0, \xi) : \xi > 0\}$.

**Identification with $(x + i0)^{-2}$ and $-\partial_x u_+$.** Let $\Gamma = \{(0, \xi) : \xi > 0\}$. For $\varepsilon > 0$, the smooth functions $u_{+,\varepsilon}(x) = (x + i\varepsilon)^{-1}$ converge to $u_+$ in $\mathcal{D}'_\Gamma(\mathbb{R})$ as $\varepsilon \to 0^+$ (since $\widehat{u_{+,\varepsilon}}(\xi) = -2\pi i e^{-\varepsilon\xi} H(\xi)$ vanishes identically on $\xi < 0$). Sequential continuity of Hörmander multiplication yields

$$
\langle u_+ \cdot u_+, \varphi \rangle = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \frac{\varphi(x)}{(x + i\varepsilon)^2}\,dx = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \frac{\varphi'(x)}{x + i\varepsilon}\,dx = \langle -\partial_x u_+, \varphi \rangle
$$

for every $\varphi \in \mathcal{S}(\mathbb{R})$. On the Fourier side, both sides match the convolution identity

$$
\widehat{u_+ \cdot u_+}(\xi) = \frac{1}{2\pi}(\widehat{u_+} * \widehat{u_+})(\xi) = -2\pi \xi H(\xi) = -i\xi \widehat{u_+}(\xi),
$$

and for any $\varphi \in C_c^\infty(\mathbb{R})$ with $\varphi(0) \neq 0$, the localized convolution

$$
\widehat{\varphi u_+^2}(\xi) = -\int_0^\infty \eta \hat{\varphi}(\xi - \eta)\,d\eta
$$

grows linearly as $-2\pi \varphi(0) \xi + O(1)$ for $\xi \to +\infty$ (equivalently, $\partial_x$ is elliptic in one dimension, so $\mathrm{WF}(\partial_x u_+) = \mathrm{WF}(u_+)$), giving $\mathrm{WF}((x + i0)^{-2}) = \{(0, \xi) : \xi > 0\}$.

## Depends on

- [Singular support and one-sided wavefront set of $u_+ = (x + i0)^{-1}$](wavefront-set-of-upper-half-plane-boundary-value.md)
- [Hörmander's wavefront multiplication criterion](../wavefront-sets/hormander-wavefront-multiplication-criterion.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)

## Proof depends on

- [Singular support and one-sided wavefront set of $u_+ = (x + i0)^{-1}$](wavefront-set-of-upper-half-plane-boundary-value.md)
- [Sokhotski–Plemelj identity and Fourier transforms of $(x \pm i0)^{-1}$](sokhotski-plemelj-identity-and-fourier-transform.md)
- [Hörmander's wavefront multiplication criterion](../wavefront-sets/hormander-wavefront-multiplication-criterion.md)
- [Hörmander topology on distributions with prescribed wavefront cone](../wavefront-sets/hormander-topology-on-distributions-with-wavefront-bound.md)
- [The full derivative of a distribution](../distributional-derivatives/exists-fderiv-distribution.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 8.2.10 and Section 3.2, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
