# Exponential fractional Brownian motion has conditional full support

Let $X$ be a fractional Brownian motion with Hurst parameter $H \in (0, 1)$, that is, a centered Gaussian process with continuous paths and covariance $\frac12 (t^{2H} + s^{2H} - |t - s|^{2H})$, let $\sigma \ne 0$ and let $f : [0, T] \to \mathbb R$ be continuous. Then $S_t = \exp(\sigma X_t + f(t))$, $t \in [0, T]$, has [conditional full support](../consistent-price-systems-and-face-lifting/conditional-full-support.md) with respect to its natural filtration, made right-continuous and complete.

## Depends on

- [Conditional full support and consistent price systems](../consistent-price-systems-and-face-lifting/conditional-full-support.md)

## Proof depends on

- [Dense range of a weighted Riemann–Liouville operator](dense-range-of-weighted-riemann-liouville-operators.md)

## Expansion

A proof must establish: the reduction of the claim to full support of the conditional law of $X|_{[v, T]}$ given $\mathcal F_v$ on the paths starting at $X_v$; the representation $X_t = \int_0^t K_H(t, s)\, dW_s$ for a Brownian motion $W$ generating the same filtration (Decreusefond and Üstünel, *Potential Analysis* 10 (1999), Corollary 3.1), so that conditionally on $\mathcal F_v$ the process is Gaussian with a deterministic covariance; that the support of a centered continuous Gaussian process is the closure of its reproducing kernel Hilbert space (Kallianpur (1971), Theorem 3); the factorization of $K_H$ through fractional integrals (Decreusefond and Üstünel, Theorem 2.1); and the density of the reproducing kernel Hilbert space, which for $0<v<T$ and $H < 1/2$ follows from the linked lemma applied twice and for $H > 1/2$ needs its own argument. Treat the Brownian case $H=1/2$ and the endpoints separately. Each of the three cited results needs its own page, linked here. Until these are in place, this page is not ready.

- Prove that it is enough to show that for each $v \in [0, T]$ the conditional law of $X|_{[v, T]}$ given $\mathcal F_v$ has full support on the continuous paths on $[v, T]$ starting at $X_v$, almost surely (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 22).
- Prove that $X_t = \int_0^t K_H(t, s)\, dW_s$ for a square-integrable kernel $K_H$ and a Brownian motion $W$ generating the same filtration as $X$ (used without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 22, citing L. Decreusefond and A. S. Üstünel, 1999, Corollary 3.1).
- Prove that conditionally on $\mathcal F_v$ the process $(X_t)_{t \in [v, T]}$ is Gaussian with mean $\int_0^v K_H(t, s)\, dW_s$ and covariance $\int_v^{t \wedge s} K_H(t, u) K_H(s, u)\, du$ (stated without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 22).
- Prove that it suffices that the centered Gaussian process $Y_t = \int_v^t K_H(t, s)\, dW_s$, $t \in [v, T]$, has full support on $C_0([v, T], \mathbb R)$ (Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, pp. 22–23).
- Prove that the support of the centered innovation $Y$ in the uniform norm is the closure of its reproducing kernel Hilbert space, the image of $L^2[v,T]$ under $K_{H,v}h(t)=\int_v^t K_H(t,s)h(s)\,ds$. Translate this support by the conditional mean for the conditional law of $X$ (used without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 23, citing G. Kallianpur, 1971, Theorem 3).
- For $0<v<T$ and $H<1/2$, prove the factorization $K_{H,v}h=c_H I^{2H}_{v+}\bigl(s^{1/2-H} I^{1/2-H}_{v+}(s^{H-1/2}h(s))\bigr)$, up to a nonzero scalar $c_H$ depending only on $H$. Here $I^\alpha_{v+}$ is the Riemann–Liouville integral starting at $v$, equivalently the integral from zero after extending the input by zero before $v$ (used without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 23, citing L. Decreusefond and A. S. Üstünel, 1999, Theorem 2.1).
- For $0<v<T$ and $H<1/2$, apply the linked density lemma twice to prove that $K_{H,v}$ maps $C_0[v,T]$ into itself with dense range (Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 24).
- For $0<v<T$ and $H>1/2$, prove the factorization $K_{H,v}h=c_H I^1_{v+}\bigl(s^{H-1/2}I^{H-1/2}_{v+}(s^{1/2-H}h(s))\bigr)$ with a nonzero $H$-dependent scalar (used without proof in Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 24, citing L. Decreusefond and A. S. Üstünel, 1999, Theorem 2.1).
- For $0<v<T$ and $H>1/2$, establish density of the kernel image in $C_0[v,T]$. For $H=1/2$ the operator is ordinary integration from $v$, whose image contains the piecewise linear paths vanishing at $v$. For $v=0<T$, approximate paths vanishing at zero by paths vanishing on an initial interval and extend inputs for the remaining interval by zero. For $v=T$ the innovation space is the singleton zero path (compare Guasoni, Rásonyi and Schachermayer, 2008, arXiv:0803.4416v1, proof of Proposition 4.2, p. 24).

## Sources

- P. Guasoni, M. Rásonyi and W. Schachermayer, "Consistent price systems and face-lifting pricing under transaction costs", *The Annals of Applied Probability* 18(2):491–520, 2008, <https://doi.org/10.1214/07-AAP461>: Section 4.2, Proposition 4.2 and its proof, with Lemmas 4.3 and 4.4.
- arXiv:0803.4416v1 (2008), read; published as P. Guasoni, M. Rásonyi and W. Schachermayer, *The Annals of Applied Probability* 18(2):491–520, 2008. The step locators follow this version.
