# Fixed-rate scale ambiguity of the normalized expected spectrum

**Lemma (derived from Bhaskar and Song, §2.1, equations (1) and (3), and §3, proof of Lemma 1, equations (7)–(8); cf. §2.4, Lemma 10).** Consider a variable-size Kingman coalescent with deterministic population size history $\eta:[0,\infty)\to(0,\infty)$, where $t$ is time before sampling and $1/\eta$ is locally integrable. Fix a sample size $n\ge 2$. For $2\le m\le n$, let $c_m(\eta)$ be the finite mean time to the first merger of $m$ lineages. For $1\le b<n$, let $\gamma_{n,b}(\eta)$ be the expected total length of branches subtending $b$ sample leaves. Assume these expected lengths have finite positive sum and write $\xi_{n,b}(\eta)=\gamma_{n,b}(\eta)/\sum_{j=1}^{n-1}\gamma_{n,j}(\eta)$ for the normalized expected spectrum. Fix a known mutation rate $\theta/2>0$ per unit of the same time, with expected segregating-site counts given by $(\theta/2)$ times the expected branch lengths in each class. Then for every $a>0$, the history $\zeta_a(t)=a\eta(t/a)$ has the same normalized expected spectrum as $\eta$, but $c_m(\zeta_a)=a c_m(\eta)$ for each $m$. Thus the normalized expected counts cannot determine the common scale of the first-coalescence means even with the rate held fixed.

**Proof.** For a history $h$, write $R_h(t)=\int_0^t 1/h(x)\,dx$ for the cumulative pairwise coalescence rate. Substituting $u=x/a$ gives

$$
R_{\zeta_a}(t)=\int_0^t \frac{dx}{a\eta(x/a)}=\int_0^{t/a}\frac{du}{\eta(u)}=R_\eta(t/a).
$$

In particular, $1/\zeta_a$ is locally integrable. The map $\eta\mapsto\zeta_a$ is the rescaling used in Lemma 10, which the source states for piecewise models under a sample-size bound; the identity above follows directly for the histories here.

With $m$ lineages, the total rate before the first merger is $\binom{m}{2}/h(t)$, so the probability that the first merger has not occurred by $t$ is $\exp(-\binom{m}{2}R_h(t))$ (Bhaskar and Song, §2.1, model and equation (1)). Integrating this survival probability gives the formula in equation (3), valid as a nonnegative tail integral even before finiteness is established:

$$
c_m(h)=\int_0^\infty \exp\!\left(-\binom{m}{2}R_h(t)\right)\,dt.
$$

Using the cumulative-rate identity and substituting $t=as$ gives

$$
c_m(\zeta_a)=a\int_0^\infty \exp\!\left(-\binom{m}{2}R_\eta(s)\right)\,ds=a c_m(\eta)<\infty.
$$

For either history $h$, let $\varphi_{n,k}(h)$ be the expected time with exactly $k$ lineages, and put $\psi_{n,k}(h)=\sum_{j=k}^n\varphi_{n,j}(h)$ for $2\le k\le n$, with $\psi_{n,n+1}(h)=0$. The [tail-sum relation](tail-sums-first-coalescence-relation.md) is equation (8) of §3:

$$
\psi_{n,k}(h)=\sum_{m=k}^n a_{km}c_m(h),\qquad a_{km}=\prod_{\substack{k\le \ell\le n\\\ell\ne m}}\frac{\binom{\ell}{2}}{\binom{\ell}{2}-\binom{m}{2}}.
$$

The coefficients are independent of $h$, so every tail sum scales by $a$. Taking consecutive differences $\varphi_{n,k}(h)=\psi_{n,k}(h)-\psi_{n,k+1}(h)$ shows the same for the individual epoch means. The [class-length representation](../class-length-representation.md), equation (7) of §3, is

$$
\gamma_{n,b}(h)=\sum_{k=2}^{n-b+1} k\frac{\binom{n-b-1}{k-2}}{\binom{n-1}{k-1}}\varphi_{n,k}(h).
$$

Thus $\gamma_{n,b}(\zeta_a)=a\gamma_{n,b}(\eta)$ for every $b$. At the fixed rate $\theta/2$, both the rate and the scale factor cancel when the expected counts are normalized:

$$
\xi_{n,b}(\zeta_a)=\frac{(\theta/2)a\gamma_{n,b}(\eta)}{\sum_{j=1}^{n-1}(\theta/2)a\gamma_{n,j}(\eta)}=\frac{\gamma_{n,b}(\eta)}{\sum_{j=1}^{n-1}\gamma_{n,j}(\eta)}=\xi_{n,b}(\eta).
$$

The survival integral for $c_2(\eta)$ is strictly positive because $R_\eta(t)$ is finite at every finite $t$. Distinct values of $a$ therefore give distinct mean vectors with the same normalized expected counts at the same mutation rate.

## Depends on

- [Expected time to the first coalescence](../first-coal-mean.md)

## Proof depends on

- [Class Length representation](../class-length-representation.md)
- [Tail sums of epoch means in terms of first-coalescence means](tail-sums-first-coalescence-relation.md)

## Sources

- A. Bhaskar and Y. S. Song, *Descartes' rule of signs and the identifiability of population demographic models from genomic variation data*, Ann. Statist. 42 (2014), 2469–2493, doi:10.1214/14-AOS1264. <https://arxiv.org/abs/1309.5056> §2.1, model and equations (1) and (3) (arXiv v3, p. 5); §2.4, Lemma 10 (p. 11, for comparison); §3, proof of Lemma 1, equations (7)–(8) (pp. 12–13).
