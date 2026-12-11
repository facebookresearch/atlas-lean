# Maz'ya–Shaposhnikova zero-order fractional limit

As the fractional order $s \to 0^+$, the rescaled Gagliardo seminorm $s [u]_{W^{s,p}(\mathbb{R}^d)}^p$ converges to $\frac{2 \omega_{d-1}}{p} \|u\|_{L^p(\mathbb{R}^d)}^p$, complementing the Bourgain–Brezis–Mironescu limit as $s \to 1^-$.

Let $d \ge 1$, let $p \in [1, \infty)$, and let $\omega_{d-1} = 2\pi^{d/2}/\Gamma(d/2)$ be the $(d-1)$-dimensional Hausdorff measure of the unit sphere in $\mathbb{R}^d$ (with $\omega_0 = 2$ for $d = 1$). If $u \in \bigcup_{0 < s < 1} W^{s,p}(\mathbb{R}^d)$, then

$$
\lim_{s \to 0^+} s \int_{\mathbb{R}^d} \int_{\mathbb{R}^d} \frac{|u(x) - u(y)|^p}{|x - y|^{d + sp}} \,dx\,dy = \frac{2 \, \omega_{d-1}}{p} \int_{\mathbb{R}^d} |u(x)|^p \,dx.
$$

For $u \in W^{1,p}(\mathbb{R}^d)$, combining this endpoint with the whole-space version of the [Bourgain–Brezis–Mironescu local limit theorem](bourgain-brezis-mironescu-limit-theorem.md) (Brezis 2002; Di Nezza–Palatucci–Valdinoci 2012, Section 4) shows that $s(1 - s) [u]_{W^{s,p}(\mathbb{R}^d)}^p$ recovers $\frac{2\omega_{d-1}}{p}\|u\|_{L^p}^p$ as $s \to 0^+$ and $\frac{\omega_{d-1}K_{p,d}}{p}\|\nabla u\|_{L^p}^p$ as $s \to 1^-$.

## Depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)

## Proof depends on

- [Fractional Sobolev–Slobodeckij spaces](fractional-sobolev-slobodeckij-spaces.md)

## Sources

- [V. Maz'ya and T. Shaposhnikova, *On the Bourgain, Brezis, and Mironescu Theorem Concerning Limiting Embeddings of Fractional Sobolev Spaces*, J. Funct. Anal. 195(2) (2002), 230–238](https://doi.org/10.1006/jfan.2002.3955), Theorem 3.
- [E. Di Nezza, G. Palatucci and E. Valdinoci, *Hitchhiker's guide to the fractional Sobolev spaces*, Bull. Sci. Math. 136(5) (2012), 521–573](https://doi.org/10.1016/j.bulsci.2011.12.004), Section 4.
