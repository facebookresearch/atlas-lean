# Sokhotski–Plemelj identity and Fourier transforms of $(x \pm i0)^{-1}$

Let $u_+ = (x + i0)^{-1}$ and $u_- = (x - i0)^{-1}$ denote the tempered-distribution limits in $\mathcal{S}'(\mathbb{R})$ of $(x \pm i\varepsilon)^{-1}$ as $\varepsilon \to 0^+$. Under $\hat{\varphi}(\xi) = \int_{\mathbb{R}} e^{-ix\xi}\varphi(x)\,dx$ (related to the $2\pi$-normalized transform by $\xi = 2\pi w$), these boundary values obey the Sokhotski–Plemelj formula and have one-sided Fourier supports.

1. **Sokhotski–Plemelj identity.** For every $\varphi \in \mathcal{S}(\mathbb{R})$,

    $$
    \langle u_\pm, \varphi \rangle = \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}} \frac{\varphi(x)}{x \pm i\varepsilon}\,dx = \lim_{\varepsilon \to 0^+} \int_{|x| \ge \varepsilon} \frac{\varphi(x)}{x}\,dx \mp i\pi \varphi(0),
    $$

    written $u_\pm = \operatorname{p.v.}\frac{1}{x} \mp i\pi \delta_0$ in $\mathcal{S}'(\mathbb{R})$. In particular, $u_+ - u_- = -2\pi i \delta_0$.

2. **One-sided Fourier transforms.** Let $H(\xi) = \mathbf{1}_{(0, \infty)}(\xi)$ be the Heaviside step function. With $\langle \hat{u}, \psi \rangle = \langle u, \hat{\psi} \rangle$ for $\psi \in \mathcal{S}(\mathbb{R})$, contour integration for $\varepsilon > 0$ gives

    $$
    \widehat{(x + i\varepsilon)^{-1}}(\xi) = -2\pi i e^{-\varepsilon \xi} H(\xi), \qquad \widehat{(x - i\varepsilon)^{-1}}(\xi) = 2\pi i e^{\varepsilon \xi} H(-\xi).
    $$

    Passing to $\varepsilon \to 0^+$ yields

    $$
    \widehat{u_+}(\xi) = -2\pi i H(\xi), \qquad \widehat{u_-}(\xi) = 2\pi i H(-\xi)
    $$

    in $\mathcal{S}'(\mathbb{R})$, so $\operatorname{supp}(\widehat{u_+}) = [0, \infty)$ and $\operatorname{supp}(\widehat{u_-}) = (-\infty, 0]$. Correspondingly, the principal value satisfies

    $$
    \widehat{\operatorname{p.v.} (1/x)}(\xi) = -i\pi \operatorname{sgn}(\xi).
    $$

## Expansion

Statement prerequisites:

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../cauchy-principal-value-exists.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

Proof prerequisites:

- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)
- [The pairing with $(x + i\varepsilon)^{-1}$](../sokhotski-plemelj-formula/u-plus-eps.md)
- [The pairing with $(x - i\varepsilon)^{-1}$](../sokhotski-plemelj-formula/u-minus-eps.md)
- [Existence of the Cauchy principal value of $\varphi(x)/x$](../cauchy-principal-value-exists.md)
- [Fourier inversion formula](../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 3.1.11 and Example 7.1.17, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
