# Singular support and one-sided wavefront set of $u_- = (x - i0)^{-1}$

On $\mathbb{R}$, the lower-half-plane boundary value $u_- = (x - i0)^{-1} \in \mathcal{S}'(\mathbb{R})$ has singular support $\{0\}$ and opposite one-sided wavefront cone $\mathrm{WF}(u_-) = \{(0, \xi) : \xi < 0\}$ under the Fourier convention $\hat{\varphi}(\xi) = \int_{\mathbb{R}} e^{-ix\xi}\varphi(x)\,dx$.

By Sokhotski–Plemelj, $u_- = \operatorname{p.v.}\frac{1}{x} + i\pi\delta_0$ agrees with $x \mapsto 1/x$ on $\mathbb{R} \setminus \{0\}$ and is singular at $0$, so $\operatorname{sing\,supp}(u_-) = \{0\}$. Its Fourier transform is $\widehat{u_-}(\xi) = 2\pi i H(-\xi)$, supported on $(-\infty, 0]$. For any $\varphi \in C_c^\infty(\mathbb{R})$ with $\varphi(0) \neq 0$,

$$
\widehat{\varphi u_-}(\xi) = \frac{1}{2\pi} (\hat{\varphi} * \widehat{u_-})(\xi) = i \int_{-\infty}^0 \hat{\varphi}(\xi - \eta)\,d\eta,
$$

which is rapidly decreasing as $\xi \to +\infty$ (since $|\xi - \eta| = \xi + |\eta| \ge \xi$ for $\xi > 0$ and $\eta \le 0$) and converges to $2\pi i \varphi(0) \neq 0$ as $\xi \to -\infty$. Equivalently, $u_- = \overline{u_+}$ (as conjugate distributions), so $\mathrm{WF}(u_-) = -\mathrm{WF}(u_+)$. Therefore

$$
\operatorname{sing\,supp}(u_-) = \{0\}, \qquad \mathrm{WF}(u_-) = \{(0, \xi) : \xi < 0\}.
$$

## Depends on

- [Hörmander's wavefront set](../wavefront-sets/hormander-wavefront-set.md)
- [Singular support of a distribution](../wavefront-sets/singular-support-of-a-distribution.md)
- [The tempered distributions $(x \pm i\varepsilon)^{-1}$ converge as $\varepsilon \to 0^+$](../sokhotski-plemelj-formula/exists-tempered-distribution-tendsto-inv.md)

## Proof depends on

- [Sokhotski–Plemelj identity and Fourier transforms of $(x \pm i0)^{-1}$](sokhotski-plemelj-identity-and-fourier-transform.md)
- [Hörmander's wavefront set](../wavefront-sets/hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](../wavefront-sets/wavefront-set-projection-and-localization.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Theorem 3.1.11, Section 8.1, and Theorem 8.1.6, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
