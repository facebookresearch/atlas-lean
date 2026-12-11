# Singular support and one-sided wavefront set of $u_+ = (x + i0)^{-1}$

On $\mathbb{R}$, the upper-half-plane boundary value $u_+ = (x + i0)^{-1} \in \mathcal{S}'(\mathbb{R})$ has singular support $\{0\}$ and strictly one-sided wavefront cone $\mathrm{WF}(u_+) = \{(0, \xi) : \xi > 0\}$ under the Fourier convention $\hat{\varphi}(\xi) = \int_{\mathbb{R}} e^{-ix\xi}\varphi(x)\,dx$.

**Exact determination.** Away from $x = 0$, $u_+$ coincides with the smooth function $x \mapsto 1/x$, whereas $u_+$ cannot be represented by a smooth function near $0$ (by Sokhotski–Plemelj, $u_+ = \operatorname{p.v.}\frac{1}{x} - i\pi\delta_0$); thus $\operatorname{sing\,supp}(u_+) = \{0\}$, so $\mathrm{WF}(u_+) \subseteq \{(0, \xi) : \xi \neq 0\}$.

Since $\widehat{u_+}(\xi) = -2\pi i H(\xi)$ is supported on $[0, \infty)$, for any $\varphi \in C_c^\infty(\mathbb{R})$ with $\varphi(0) \neq 0$ the localized Fourier transform is the convolution

$$
\widehat{\varphi u_+}(\xi) = \frac{1}{2\pi} (\hat{\varphi} * \widehat{u_+})(\xi) = -i \int_0^\infty \hat{\varphi}(\xi - \eta)\,d\eta.
$$

Because $\hat{\varphi} \in \mathcal{S}(\mathbb{R})$, the two half-lines behave oppositely:

- For $\xi < 0$ and $\eta \ge 0$, $|\xi - \eta| = |\xi| + \eta \ge |\xi|$, so rapid decay of $\hat{\varphi}$ gives $|\widehat{\varphi u_+}(\xi)| \le C_N (1 + |\xi|)^{-N}$ for every $N \ge 0$. Hence $(0, \xi) \notin \mathrm{WF}(u_+)$ for all $\xi < 0$.
- For $\xi \to +\infty$, substituting $t = \xi - \eta$ yields

    $$
    \int_0^\infty \hat{\varphi}(\xi - \eta)\,d\eta = \int_{-\infty}^\xi \hat{\varphi}(t)\,dt \longrightarrow \int_{-\infty}^\infty \hat{\varphi}(t)\,dt = 2\pi \varphi(0) \neq 0,
    $$

    so $\widehat{\varphi u_+}(\xi) \to -2\pi i \varphi(0) \neq 0$ does not decay. Hence $(0, \xi) \in \mathrm{WF}(u_+)$ for all $\xi > 0$.

Therefore

$$
\operatorname{sing\,supp}(u_+) = \{0\}, \qquad \mathrm{WF}(u_+) = \{(0, \xi) : \xi > 0\}.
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
