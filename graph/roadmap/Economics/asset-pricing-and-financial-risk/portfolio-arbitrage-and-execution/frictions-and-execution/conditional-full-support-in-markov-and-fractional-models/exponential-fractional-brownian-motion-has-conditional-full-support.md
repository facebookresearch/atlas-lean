# Exponential fractional Brownian motion has conditional full support

Let $X$ be a fractional Brownian motion with Hurst parameter $H \in (0, 1)$, that is, a centered Gaussian process with continuous paths and covariance $\frac12 (t^{2H} + s^{2H} - |t - s|^{2H})$, let $\sigma \ne 0$ and let $f : [0, T] \to \mathbb R$ be continuous. Then $S_t = \exp(\sigma X_t + f(t))$, $t \in [0, T]$, has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) with respect to its natural filtration, made right-continuous and complete.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)

## Proof depends on

- [Dense range of a weighted Riemann–Liouville operator](dense-range-of-weighted-riemann-liouville-operators.md)
- [Brownian Volterra representation of fractional Brownian motion](brownian-volterra-representation-of-fractional-brownian-motion.md)
- [Conditional Gaussian law of fractional Brownian motion](conditional-gaussian-law-of-fractional-brownian-motion.md)
- [Support of the fractional Brownian innovation](support-of-the-fractional-brownian-innovation.md)
- [Fractional integral factorization of the fractional Brownian kernel](fractional-integral-factorization-of-the-fractional-brownian-kernel.md)

## Expansion

The [Brownian Volterra representation](brownian-volterra-representation-of-fractional-brownian-motion.md) identifies the past filtration, and the [conditional Gaussian law](conditional-gaussian-law-of-fractional-brownian-motion.md) separates the past-dependent mean from the future innovation. The [support of the innovation](support-of-the-fractional-brownian-innovation.md) is the uniform closure of the truncated kernel range. Choosing the kernel given by the [fractional integral factorization](fractional-integral-factorization-of-the-fractional-brownian-kernel.md) gives two factors to which the [weighted dense-range lemma](dense-range-of-weighted-riemann-liouville-operators.md) applies when $0<v<T$ and $H<1/2$. The lemma assumes a positive lower endpoint, so $v=0$ needs a separate argument: the weight $s^{H-1/2}$ is singular there. At $v=T$ the innovation is zero. To complete the proof, treat $v=0$, establish density for $1/2<H<1$, handle the Brownian case $H=1/2$, and show that the path map $x\mapsto\exp(\sigma x+f)$ carries conditional support on real paths starting at $X_v$ to conditional support on positive paths starting at $S_v$, without changing the natural filtration.

- Prove that it is enough to show that for each $v \in [0, T]$ the conditional law of $X|_{[v, T]}$ given $\mathcal F_v$ has full support on the continuous paths on $[v, T]$ starting at $X_v$, almost surely (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 22).
- Prove that it suffices that the centered Gaussian process $Y_t = \int_v^t K_H(t, s)\, dW_s$, $t \in [v, T]$, has full support on $C_0([v, T], \mathbb R)$ (Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, pp. 22–23).
- For $0<v<T$ and $H<1/2$, apply the linked density lemma twice to prove that $K_{H,v}h(t)=\int_v^t K_H(t,s)h(s)\,ds$ maps $C_0[v,T]$ into itself with dense range (Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 24).
- For $0<v<T$ and $H>1/2$, establish density of the kernel image in $C_0[v,T]$. For $H=1/2$ the operator is ordinary integration from $v$, whose image contains the piecewise linear paths vanishing at $v$. For $v=0<T$, approximate paths vanishing at zero by paths vanishing on an initial interval and extend inputs for the remaining interval by zero. For $v=T$ the innovation space is the singleton zero path (compare Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 24).

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, Proposition 4.2 and its proof, with Lemmas 4.3 and 4.4.
- arXiv:0803.4416v1 (2008), read; published as P. Guasoni, M. Rásonyi and W. Schachermayer, *The Annals of Applied Probability* 18(2):491–520, 2008. The step locators follow this version.
