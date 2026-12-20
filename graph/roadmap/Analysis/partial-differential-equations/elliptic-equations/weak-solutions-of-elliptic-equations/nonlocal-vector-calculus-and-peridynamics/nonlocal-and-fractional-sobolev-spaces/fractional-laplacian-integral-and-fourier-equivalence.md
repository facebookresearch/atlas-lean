# Equivalence of integral and Fourier fractional Laplacians

For $s \in (0, 1)$ and Schwartz functions $u \in \mathcal{S}(\mathbb{R}^d)$, the singular-integral fractional Laplacian $(-\Delta)^s u$ equals the Fourier multiplier $\mathcal{F}^{-1}(|\xi|^{2s}\mathcal{F}u)$ with normalizing constant $C_{d,s}$, and its $L^2$ pairing equals $\frac{C_{d,s}}{2}[u]_{H^s(\mathbb{R}^d)}^2$.

Let $d \ge 1$ and $s \in (0, 1)$, and adopt the angular-frequency Fourier transform convention

$$
(\mathcal{F} u)(\xi) = \int_{\mathbb{R}^d} e^{-i x \cdot \xi} u(x)\,dx, \qquad (\mathcal{F}^{-1} v)(x) = \frac{1}{(2\pi)^d} \int_{\mathbb{R}^d} e^{i x \cdot \xi} v(\xi)\,d\xi.
$$

Define the normalizing constant

$$
C_{d, s} = \left( \int_{\mathbb{R}^d} \frac{1 - \cos(\zeta_1)}{|\zeta|^{d + 2s}} \,d\zeta \right)^{-1} > 0.
$$

Then for every $u \in \mathcal{S}(\mathbb{R}^d)$, the following three identities hold.

**(1) Principal-value and second-difference integral formulas.** For every $x \in \mathbb{R}^d$,

$$
(-\Delta)^s u(x) := C_{d,s} \lim_{\varepsilon \to 0^+} \int_{\mathbb{R}^d \setminus B_\varepsilon(x)} \frac{u(x) - u(y)}{|x - y|^{d + 2s}} \,dy = -\frac{C_{d,s}}{2} \int_{\mathbb{R}^d} \frac{u(x + y) + u(x - y) - 2 u(x)}{|y|^{d + 2s}} \,dy,
$$

where the second integral converges absolutely.

**(2) Fourier multiplier identity.** The singular-integral operator satisfies

$$
\mathcal{F}\bigl((-\Delta)^s u\bigr)(\xi) = |\xi|^{2s} (\mathcal{F} u)(\xi) \qquad \text{for all } \xi \in \mathbb{R}^d.
$$

Under the cyclic-frequency convention $\hat{u}(\nu) = \int_{\mathbb{R}^d} e^{-2\pi i x \cdot \nu} u(x)\,dx$, the multiplier becomes $(2\pi |\nu|)^{2s}$.

**(3) Gagliardo–Plancherel energy identity.** For every $u \in H^s(\mathbb{R}^d)$,

$$
[u]_{H^s(\mathbb{R}^d)}^2 = \frac{2}{C_{d,s}} \cdot \frac{1}{(2\pi)^d} \int_{\mathbb{R}^d} |\xi|^{2s} |(\mathcal{F} u)(\xi)|^2 \,d\xi,
$$

and for every $u \in \mathcal{S}(\mathbb{R}^d)$,

$$
\langle (-\Delta)^s u, u \rangle_{L^2(\mathbb{R}^d)} = \frac{C_{d,s}}{2} [u]_{H^s(\mathbb{R}^d)}^2.
$$

## Remarks

The source's claims beyond the statement above. Stinga (2019, Section 2, equation (11)) writes the constant of the same pointwise formula as

$$
c_{n, s} = \frac{4^s \,\Gamma(n/2 + s)}{|\Gamma(-s)|\,\pi^{n/2}} = \frac{s(1 - s)\,4^s \,\Gamma(n/2 + s)}{\Gamma(2 - s)\,\pi^{n/2}}.
$$

## Depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Fourier transform on the Schwartz space](../../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Proof depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)
- [Fourier transform on the Schwartz space](../../../../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)
- [Fourier inversion formula](../../../../../harmonic-analysis/fourier-transform/fourier-inv-fourier-eq.md)

## Sources

- [E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136(5) (2012), 521–573](https://doi.org/10.1016/j.bulsci.2011.12.004), Section 3, Lemma 3.2 and Propositions 3.3, 3.4, and 3.6.
- [P. R. Stinga, *User's guide to the fractional Laplacian and the method of semigroups*, in Handbook of Fractional Calculus with Applications, Vol. 2, De Gruyter, 2019, pp. 235–266](https://doi.org/10.1515/9783110571660-012), Section 2.
