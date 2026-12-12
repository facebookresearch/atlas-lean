# Fixed-norm LWE reduces to CLWE

Gupte–Vafa–Vaikuntanathan reduce decision LWE whose integer secrets all have Euclidean norm $r$ to decision CLWE with secret $s/r$, in the same dimension $n$ and with the same number $m$ of samples, with frequency $\gamma=r\sqrt{\ln m+\ln n+\omega(\log\lambda)}$ and noise $\beta=O(\sigma/q)$, losing only a negligible additive amount of advantage.

Let $\lambda$ be the security parameter, $\mathrm{negl}(\lambda)$ a function of $\lambda$ that is eventually smaller than every inverse polynomial, and $\omega(\log\lambda)$ a function $f$ with $f(\lambda)/\log\lambda\to\infty$. Let $D_{\mathbb{Z},\sigma}$ be the discrete Gaussian on $\mathbb{Z}$ with probabilities proportional to $\rho_\sigma(x)=\exp(-\pi x^2/\sigma^2)$. For a distribution $\mathcal{S}$ on $\mathbb{Z}^n$, $\mathrm{LWE}(m,\mathbb{Z}_q^n,\mathcal{S},D_{\mathbb{Z},\sigma})$ is the law of the $m$ pairs $(a_i,\langle s,a_i\rangle+e_i \bmod q)\in\mathbb{Z}_q^n\times\mathbb{Z}_q$, with $a_i$ uniform in $\mathbb{Z}_q^n$, one secret $s\sim\mathcal{S}$ and $e_i\sim D_{\mathbb{Z},\sigma}$, all independent: [LWE with a prescribed secret distribution](../../cryptography/public-key/lattice-and-code-based-cryptography/small-and-sparse-secret-lwe/lwe-with-a-secret-distribution.md), with the secret $s \bmod q$ and the error $D_{\mathbb{Z},\sigma} \bmod q$. It is compared with the uniform distribution $U(\mathbb{Z}_q^{n\times m}\times\mathbb{Z}_q^m)$. Write $\frac1r\mathcal{S}$ for the law of $s/r$, $s\sim\mathcal{S}$, and $\mathrm{CLWE}(m,D_1^n,\frac1r\mathcal{S},\gamma,\beta)$ and $D_1^{n\times m}\times U(\mathbb{T}^m)$ as on [CLWE with sample and secret distributions](clwe-with-sample-and-secret-distributions.md). An algorithm distinguishing $D$ from $D'$ has advantage $\Pr_{x\sim D}[\mathcal{A}(x)=1]-\Pr_{x\sim D'}[\mathcal{A}(x)=1]$.

**Theorem.** Let $n,m,q\in\mathbb{N}$, $\sigma>0$ and $r\ge1$, and let $\mathcal{S}$ be a distribution on $\mathbb{Z}^n$ all of whose support vectors have Euclidean norm $r$. Assume

$$
\sigma\ \ge\ 3r\sqrt{\ln m+\ln n+\omega(\log\lambda)} .
$$

The reduction produces the parameters

$$
\gamma=r\sqrt{\ln m+\ln n+\omega(\log\lambda)},\qquad \beta=\frac{\sigma_3}{q}\ \text{ for a width }\sigma_3=O(\sigma),
$$

so that $\beta=O(\sigma/q)$. If no algorithm running in time $T+\mathrm{poly}(n,m,\log q,\log\sigma,\log\lambda)$ distinguishes $\mathrm{LWE}(m,\mathbb{Z}_q^n,\mathcal{S},D_{\mathbb{Z},\sigma})$ from $U(\mathbb{Z}_q^{n\times m}\times\mathbb{Z}_q^m)$ with advantage at least $\epsilon-\mathrm{negl}(\lambda)$, then no algorithm running in time $T$ distinguishes $\mathrm{CLWE}(m,D_1^n,\frac1r\mathcal{S},\gamma,\beta)$ from $D_1^{n\times m}\times U(\mathbb{T}^m)$ with advantage $\epsilon$.

The proof's widths are $\sigma_2=\sqrt{\sigma^2+4\ln m+\omega(\log\lambda)}$ after the first step and $\sigma_3=\sqrt{\sigma_2^2+9r^2(\ln n+\ln m+\omega(\log\lambda))}$ after the second.

## Proof sketch

The reduction has three steps, each mapping the LWE distribution to one negligibly close to the next and the uniform distribution to one negligibly close to the next uniform one. First (their Lemma 15), adding continuous Gaussian noise to each label turns the discrete error $D_{\mathbb{Z},\sigma}$ into a continuous error of width $\sigma_2$, with labels in $\mathbb{T}_q=\mathbb{R}/q\mathbb{Z}$. Second (their Lemma 16), adding a continuous Gaussian vector to each $a_i$ makes it uniform on $\mathbb{T}_q^n$; because every secret has norm $r$, the extra error $-\langle a',s\rangle$ has the same law for every secret, and the error width becomes $\sigma_3$. Third (their Lemmas 17 and 18), each $a_i/q\in\mathbb{T}^n$ is lifted to a vector $y\equiv a_i/q \pmod 1$ close to the Gaussian $D_\tau^n$ with $\tau=\sqrt{\ln n+\ln m+\omega(\log\lambda)}$, and the sample $(y/\tau, b/q)$ is a CLWE sample with secret $s/r$, frequency $\gamma=r\tau$ and noise $\sigma_3/q$. The first step needs $\sigma\ge\sqrt{4\ln m+\omega(\log\lambda)}$ and the second $\sigma_2\ge3r\sqrt{\ln m+\ln n+\omega(\log\lambda)}$, both implied by the hypothesis. The secret distribution stays $\frac1r\mathcal{S}$; [A random rotation makes the CLWE secret uniform](random-rotation-makes-the-clwe-secret-uniform.md) turns it into a uniform one.

## Expansion

A good expansion adds pages for:

- the LWE distribution $\mathrm{LWE}(m,A,\mathcal{S},E)$ with a sample distribution $A$ on $\mathbb{R}^n$ and an error distribution $E$ on $\mathbb{R}$, labels taken modulo $q$ (Gupte–Vafa–Vaikuntanathan, Definition 5), which the intermediate steps use;
- the step from discrete to continuous errors (their Lemma 15);
- the step from discrete to continuous samples for fixed-norm secrets (their Lemma 16);
- the lift of a uniform point of $\mathbb{T}^n$ to a vector close to a continuous Gaussian (their Lemma 17), with its tools: an efficient sampler for the discrete Gaussian $D_{\mathbb{Z}+z,\tau}$ (they cite Brakerski, Langlois, Peikert, Regev and Stehlé, Section 5.1 of the full version) and the bound $\rho_s(\Lambda+c)\in[\frac{1-\epsilon}{1+\epsilon},1]\cdot\rho_s(\Lambda)$ for $s\ge\eta_\epsilon(\Lambda)$ (their Lemma 5, implicit in Micciancio and Regev's Lemma 4.4);
- the step from LWE with continuous samples to CLWE (their Lemma 18);
- the distribution of the sum of an inner product with a discrete Gaussian and a continuous Gaussian (their Lemma 3, Regev's Corollary 3.10), used in the first two steps.

## Depends on

- [CLWE with sample and secret distributions](clwe-with-sample-and-secret-distributions.md)
- [LWE with a prescribed secret distribution](../../cryptography/public-key/lattice-and-code-based-cryptography/small-and-sparse-secret-lwe/lwe-with-a-secret-distribution.md)
- [Gaussian function, Gaussian mass and discrete Gaussian on a lattice](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/discrete-gaussian-on-a-lattice.md)
- [Distinguishing advantage](../../cryptography/security-games/games-and-advantages/advantage.md)

## Proof depends on

- [Smoothing parameter bound from the n-th successive minimum](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/smoothing-parameter-successive-minimum-bound.md)
- [A Gaussian reduced modulo a lattice is close to uniform](../../cryptography/public-key/lattice-and-code-based-cryptography/lattice-gaussians-and-smoothing-parameter/gaussian-modulo-lattice-is-close-to-uniform.md)

## Sources

- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3: Section 3 (notation and Lemmas 2–5, pp. 9–11), Section 5, Theorem 6 with its parameter setting (p. 20), Lemmas 15–18 (pp. 20–23) and the proof of Theorem 6 (p. 24).
