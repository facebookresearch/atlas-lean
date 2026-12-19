# Quantitative reduction from LWE to sign-secret LWE

Gupte–Vafa–Vaikuntanathan state Micciancio's reduction from standard LWE to LWE with secrets in $\{-1,1\}^{n+1}$ with explicit time and advantage: hardness of standard decision LWE in dimension $\ell$ with $n+1$ samples at advantage $(\epsilon-\mathrm{negl}(\lambda))/(2m)$ gives hardness of sign-secret LWE with $m$ samples and error width $2\sigma\sqrt{n+1}$ at advantage $\epsilon$, when $n\ge2\ell\log_2q+\omega(\log\lambda)$.

Let $\lambda$ be the security parameter, $\mathrm{negl}(\lambda)$ a function of $\lambda$ that is eventually smaller than every inverse polynomial, and $\omega(\log\lambda)$ a function $f$ with $f(\lambda)/\log\lambda\to\infty$. Let $D_{\mathbb{Z},\sigma}$ be the discrete Gaussian on $\mathbb{Z}$ with probabilities proportional to $\exp(-\pi x^2/\sigma^2)$. Write $\mathrm{LWE}(N,\mathbb{Z}_q^{d},\mathcal{S},D_{\mathbb{Z},\sigma})$ for the law of $N$ pairs $(a_i,\langle s,a_i\rangle+e_i \bmod q)$ with $a_i$ uniform in $\mathbb{Z}_q^{d}$, one secret $s\sim\mathcal{S}$ and $e_i\sim D_{\mathbb{Z},\sigma}$, all independent, where $\mathcal{S}=\mathbb{Z}_q^{d}$ means a uniform secret in $\mathbb{Z}_q^{d}$ and $\mathcal{S}=\{-1,1\}^{d}$ a uniform sign secret ([LWE with a prescribed secret distribution](lwe-with-a-secret-distribution.md)). Each is compared with the uniform distribution on $\mathbb{Z}_q^{d\times N}\times\mathbb{Z}_q^{N}$.

**Theorem.** Let $T\ge0$ and $\epsilon>0$, let $q,\ell,n,m$ be integers and $\sigma$ real, and assume

$$
\frac{\log q}{2^{\ell}}=\mathrm{negl}(\lambda),\qquad \sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m},\qquad n\ge2\ell\log_2q+\omega(\log\lambda).
$$

Let $\sigma'=2\sigma\sqrt{n+1}$. If no algorithm running in time $T+\mathrm{poly}(\ell,n,m,\log q,\log\lambda)$ distinguishes $\mathrm{LWE}(n+1,\mathbb{Z}_q^{\ell},\mathbb{Z}_q^{\ell},D_{\mathbb{Z},\sigma})$ from $U(\mathbb{Z}_q^{\ell\times(n+1)}\times\mathbb{Z}_q^{n+1})$ with advantage at least $(\epsilon-\mathrm{negl}(\lambda))/(2m)$, then no algorithm running in time $T$ distinguishes $\mathrm{LWE}(m,\mathbb{Z}_q^{n+1},\{-1,1\}^{n+1},D_{\mathbb{Z},\sigma'})$ from $U(\mathbb{Z}_q^{(n+1)\times m}\times\mathbb{Z}_q^{m})$ with advantage at least $\epsilon$.

Micciancio's asymptotic form, for polynomial-time distinguishers, is [Hardness of LWE with sign secrets from standard LWE](binary-secret-lwe-hardness.md).

## Expansion

A good expansion adds pages for:

- Micciancio's Theorem 3.1 with its Claims 3.2 and 3.3, in the quantitative form with the conditions of Gupte–Vafa–Vaikuntanathan's Remark 2;
- the reduction from vector-secret to matrix-secret LWE with its advantage loss (Micciancio, Lemma 2.9);
- the lemmas Theorem 3.1 uses: the Leftover Hash Lemma (Micciancio, Lemma 2.1, used for Claim 3.3), the bound on primitive vectors (his Lemma 2.2), the convolution lemma, by which an integer combination of independent discrete Gaussians is close to one discrete Gaussian (his Lemma 2.5, used in Claim 3.2 to obtain the width $2\sigma\sqrt{n+1}$), the Gaussian projection lemma (his Lemma 2.6) and the gadget matrix (his Lemma 2.7), which the expansion of [Hardness of LWE with sign secrets from standard LWE](binary-secret-lwe-hardness.md) also needs.

## Depends on

- [LWE with a prescribed secret distribution](lwe-with-a-secret-distribution.md)
- [Learning with errors](../../hardness-assumptions/learning-with-errors.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Distinguishing advantage](../../../security-games/games-and-advantages/advantage.md)

## Proof depends on

None.

## Proof outline

The proof is Micciancio's Theorem 3.1 with his Lemma 2.9. His Theorem 3.1 gives an efficient transformation that maps a uniform matrix to a distribution statistically close to sign-secret LWE with error width $2\sigma\sqrt{n+1}$ (his Claim 3.2), and maps LWE with a $k\times m$ secret matrix and $n-1$ samples to a distribution statistically close to LWE with a $(k+1)\times m$ secret matrix, $n+1$ samples and error width $2\sigma$ (his Claim 3.3); his Lemma 2.9 reduces LWE with a secret vector to LWE with a secret matrix.

## Remarks

The source's claims beyond the statement above. Remark 2 (p. 25): "The requirements $q \le 2^{\mathrm{poly}(n)}$ and $\ell \ge \omega(\log n)$ in [Mic18] are needed only to make sure that the first row of a primitive matrix is close to uniform over $\mathbb{Z}_q$. Indeed, Lemma 2.2 of [Mic18] shows the statistical distance is at most $\log(q)/2^\ell$. Thus, the requirement $\log(q)/2^\ell = \mathrm{negl}(\lambda)$ is sufficient." and "We require $\sigma \ge 4\sqrt{\omega(\log \lambda) + \ln n + \ln m}$ instead of $\sigma \ge \omega(\sqrt{\log n})$ for various triangle inequalities to go through to get $\mathrm{negl}(\lambda)$ overall statistical distance."

## Sources

- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3: Section 3 (notation, p. 9), Section 3.2, Definition 5 (p. 11), and Section 5.1, Theorem 7 and Remark 2 (p. 25).
- Daniele Micciancio, "On the Hardness of Learning With Errors with Binary Secrets", Theory of Computing 14(13):1–17, 2018, https://doi.org/10.4086/toc.2018.v014a013, Lemmas 2.1, 2.2, 2.5, 2.6, 2.7 and 2.9, Theorem 3.1 and Claims 3.2 and 3.3.
