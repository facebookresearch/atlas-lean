# Continuous LWE is as hard as LWE

Gupte–Vafa–Vaikuntanathan reduce standard decision LWE in dimension $\ell$ to decision CLWE in dimension $n\ge2\ell\log_2q+\omega(\log\lambda)$, with frequency $\gamma=\sqrt n\sqrt{\ln m+\ln n+\omega(\log\lambda)}$ and noise $\beta=O(\sigma\sqrt n/q)$ produced by the reduction, losing a factor $2m$ in advantage.

Write $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ for $m$ CLWE samples in dimension $n$ with vectors from $D_{\mathbb{R}^n}$ and a uniformly random unit secret, $\mathbb{T}=[0,1)$, and $\mathrm{LWE}(m,\mathbb{Z}_q^{\ell},\mathbb{Z}_q^{\ell},D_{\mathbb{Z},\sigma})$ for $m$ standard LWE samples with uniform secret in $\mathbb{Z}_q^{\ell}$; $\lambda$ is the security parameter.

**Theorem.** Let $T\ge0$, let $q,\ell,n,m\in\mathbb{N}$ with $m>n$ and $\sigma,\epsilon>0$, and assume $\log(q)/2^{\ell}=\mathrm{negl}(\lambda)$, $n\ge 2\ell\log_2q+\omega(\log\lambda)$ and $\sigma\ge C\sqrt{\ln m+\omega(\log\lambda)}$ for a universal constant $C$. The reduction produces the parameters

$$
\gamma=\sqrt n\cdot\sqrt{\ln m+\ln n+\omega(\log\lambda)},\qquad \beta=\frac{\sigma_3}{q}\ \text{ for a width }\sigma_3=O(\sigma\sqrt n),
$$

so that $\beta=O(\sigma\sqrt n/q)$. If no algorithm running in time $T+\mathrm{poly}(\ell,n,m,\log q,\log\sigma,\log\lambda)$ distinguishes $\mathrm{LWE}(m,\mathbb{Z}_q^{\ell},\mathbb{Z}_q^{\ell},D_{\mathbb{Z},\sigma})$ from uniform with advantage at least $(\epsilon-\mathrm{negl}(\lambda))/(2m)$, then no $T$-time algorithm distinguishes $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ from $D_1^{n\times m}\times U(\mathbb{T}^m)$ with advantage at least $\epsilon$.

## Depends on

- [Continuous learning with errors (CLWE)](continuous-lwe.md)
- [Learning with errors](../../cryptography/public-key/hardness-assumptions/learning-with-errors.md)
- [Distinguishing advantage](../../cryptography/security-games/games-and-advantages/advantage.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)

## Proof depends on

- [Quantitative reduction from LWE to sign-secret LWE](../../cryptography/public-key/lattice-and-code-based-cryptography/small-and-sparse-secret-lwe/quantitative-reduction-from-lwe-to-sign-secret-lwe.md)
- [Fixed-norm LWE reduces to CLWE](fixed-norm-lwe-reduces-to-clwe.md)
- [A random rotation makes the CLWE secret uniform](random-rotation-makes-the-clwe-secret-uniform.md)

## Proof outline

The proof (Corollary 5) has three steps. First, [the quantitative reduction from LWE to sign-secret LWE](../../cryptography/public-key/lattice-and-code-based-cryptography/small-and-sparse-secret-lwe/quantitative-reduction-from-lwe-to-sign-secret-lwe.md) (Gupte–Vafa–Vaikuntanathan, Theorem 7, from Micciancio's Theorem 3.1 and Lemma 2.9), applied with $n-1$ in place of $n$, gives hardness of LWE with secrets uniform on $\{-1,1\}^n$, $m$ samples and error width $\sigma_1=2\sigma\sqrt n$, at advantage $\epsilon$ from advantage $(\epsilon-\mathrm{negl})/(2m)$ for standard LWE with $n$ samples; since $m>n$, hardness with $m$ samples implies hardness with $n$. Second, [the reduction from fixed-norm LWE to CLWE](fixed-norm-lwe-reduces-to-clwe.md) (their Theorem 6), which preserves dimension and number of samples, applies with $r=\sqrt n$ and yields the stated $\gamma$ and $\beta=\sigma_3/q$. Since $m>n$, the hypothesis $\sigma\ge C\sqrt{\ln m+\omega(\log\lambda)}$ with $C$ large enough gives both the condition $\sigma\ge4\sqrt{\omega(\log\lambda)+\ln n+\ln m}$ of Theorem 7 and the condition $\sigma_1\ge3\sqrt n\sqrt{\ln m+\ln n+\omega(\log\lambda)}$ of Theorem 6. Third, [a uniformly random rotation applied to all samples](random-rotation-makes-the-clwe-secret-uniform.md) turns the discrete secret $\frac1{\sqrt n}\{-1,1\}^n$ into a uniform unit vector (their Lemma 19, Claim 2.22 of Bruna et al.).

## Remarks

The source's claims beyond the statement above. Remark 3 (p. 25): "Note that for reasonable parameter settings of CLWE (namely where $\beta \ll 1$), we require $q/\sigma \gg \sqrt{n}$."

## Sources

- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3: Theorem 6 (p. 20), Lemma 19 (p. 24), Theorem 7, Corollary 5 and Remark 3 (p. 25), and the proof of Corollary 5 (p. 26).
- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021; numbers from arXiv:2005.09595v2, Claim 2.22 (p. 10).
