# A random rotation makes the CLWE secret uniform

Applying one uniformly random rotation to all sample vectors turns CLWE samples whose hidden unit vector is drawn from any distribution into CLWE samples with a uniformly random hidden unit vector, and leaves Gaussian vectors with uniform labels unchanged. Hence CLWE with a uniform secret is at least as hard as CLWE with any secret distribution on the unit sphere.

Write $\mathrm{CLWE}(m,D_1^n,\mathcal{S},\gamma,\beta)$ for $m$ samples in dimension $n$ with Gaussian vectors and a secret drawn from $\mathcal{S}$, and $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ for a secret uniform on the unit sphere $S^{n-1}$, as on [CLWE with sample and secret distributions](clwe-with-sample-and-secret-distributions.md); $D_1^{n\times m}\times U(\mathbb{T}^m)$ is $m$ independent vectors from $D_1^n$ with independent uniform labels in $\mathbb{T}=[0,1)$. An algorithm $\mathcal{A}$ distinguishing two distributions $D$ and $D'$ has advantage $\Pr_{x\sim D}[\mathcal{A}(x)=1]-\Pr_{x\sim D'}[\mathcal{A}(x)=1]$, the probabilities also over the internal randomness of $\mathcal{A}$.

**Lemma.** Let $n,m\in\mathbb{N}$, $\gamma\in\mathbb{R}$, $\beta>0$, and let $\mathcal{S}$ be a distribution on $\mathbb{R}^n$ supported on unit vectors. For every $\epsilon$: if no algorithm running in time $T+\mathrm{poly}(n,m)$ has advantage $\epsilon$ in distinguishing $\mathrm{CLWE}(m,D_1^n,\mathcal{S},\gamma,\beta)$ from $D_1^{n\times m}\times U(\mathbb{T}^m)$, then no algorithm running in time $T$ has advantage $\epsilon$ in distinguishing $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ from $D_1^{n\times m}\times U(\mathbb{T}^m)$.

The reduction draws one uniformly random rotation matrix $R\in\mathbb{R}^{n\times n}$, fixed for all samples, and replaces each sample $(a,z)$ by $(Ra,z)$. It maps $\mathrm{CLWE}(m,D_1^n,\mathcal{S},\gamma,\beta)$ exactly onto $\mathrm{CLWE}(m,D_1^n,\gamma,\beta)$ and $D_1^{n\times m}\times U(\mathbb{T}^m)$ onto itself, so a distinguisher keeps its advantage. The source states the lemma without naming the advantage; its proof gives this exact correspondence.

For a point mass $\mathcal{S}$ at a fixed unit vector $w$ this is the reduction from worst-case to average-case CLWE stated on [Continuous learning with errors (CLWE)](continuous-lwe.md).

## Proof sketch

If $(a,z)$ is a CLWE sample with secret $s$, then $z=\gamma\langle a,s\rangle+e=\gamma\langle Ra,Rs\rangle+e \bmod 1$, so $(Ra,z)$ is a CLWE sample with secret $w=Rs$. For every fixed $R$, $Ra\sim D_1^n$ because $D_1^n$ is spherically symmetric, independently of $R$; for a uniformly random rotation and every fixed unit vector $s$, $w=Rs$ is a uniformly random unit vector, so averaging over $s\sim\mathcal{S}$ gives a uniform secret. For samples from $D_1^{n\times m}\times U(\mathbb{T}^m)$, $(Ra,z)$ has the same law as $(a,z)$.

## Depends on

- [CLWE with sample and secret distributions](clwe-with-sample-and-secret-distributions.md)
- [Distinguishing advantage](../../cryptography/security-games/games-and-advantages/advantage.md)

## Proof depends on

None.

## Sources

- Aparna Gupte, Neekon Vafa, Vinod Vaikuntanathan, "Continuous LWE is as Hard as LWE & Applications to Learning Gaussian Mixtures", IEEE FOCS 2022; numbers from arXiv:2204.02550v3: Section 3 (advantage, p. 9) and Section 5, Lemma 19 with its proof (p. 24).
- Joan Bruna, Oded Regev, Min Jae Song, Yi Tang, "Continuous LWE", ACM STOC 2021; numbers from arXiv:2005.09595v2, Section 2.3, Claim 2.22 with its proof (p. 10).
