# Damped Fourier representation of call prices

Multiplying the call price by an exponential in log-strike makes it integrable, and its Fourier transform is an explicit ratio of the log-price characteristic function to a quadratic that never vanishes, enabling fast Fourier pricing.

**Setting.** Let $r$ be constant, $T>0$, $s_T=\ln S_T$ under the pricing measure $\mathbb{Q}$ with characteristic function $\varphi(u)=\mathbb{E}_{\mathbb{Q}}[e^{ius_T}]$, and $C(k)=e^{-rT}\mathbb{E}_{\mathbb{Q}}[(e^{s_T}-e^k)^+]$ for log-strike $k\in\mathbb{R}$. Fix $\alpha>0$ with $\mathbb{E}_{\mathbb{Q}}[S_T^{1+\alpha}]<\infty$ and put $c(k)=e^{\alpha k}C(k)$.

**Lemma (Carr and Madan 1999).** The function $c$ is integrable, with $\int_{\mathbb{R}}c(k)\,\mathrm{d}k=e^{-rT}\mathbb{E}[S_T^{1+\alpha}]/(\alpha(\alpha+1))$, and for every $v\in\mathbb{R}$

$$
\psi(v):=\int_{\mathbb{R}}e^{ivk}c(k)\,\mathrm{d}k=\frac{e^{-rT}\varphi\big(v-(\alpha+1)i\big)}{\alpha^2+\alpha-v^2+i(2\alpha+1)v}.
$$

The denominator equals $(\alpha+iv)(\alpha+1+iv)$ and is nonzero for all real $v$ because $\alpha>0$. Since $|\psi(v)|\le e^{-rT}\mathbb{E}[S_T^{1+\alpha}]/|(\alpha+iv)(\alpha+1+iv)|$ is integrable and $c$ is continuous,

$$
C(k)=\frac{e^{-\alpha k}}{\pi}\int_0^\infty\operatorname{Re}\big(e^{-ivk}\psi(v)\big)\,\mathrm{d}v .
$$

**Proof idea.** Integrating in $k$ up to $s$ gives $\int e^{(\alpha+iv)k}(e^{s}-e^k)^+\,\mathrm{d}k=e^{(\alpha+1+iv)s}/((\alpha+iv)(\alpha+1+iv))$. Take expectations and exchange them with the integral by Fubini's theorem, which is justified by Tonelli's theorem for the absolute value.

## Depends on

None.

## Proof depends on

None.

## Sources

- [P. Carr and D. Madan, Option valuation using the fast Fourier transform, Journal of Computational Finance 2 (1999), 61-73](https://doi.org/10.21314/jcf.1999.043)
