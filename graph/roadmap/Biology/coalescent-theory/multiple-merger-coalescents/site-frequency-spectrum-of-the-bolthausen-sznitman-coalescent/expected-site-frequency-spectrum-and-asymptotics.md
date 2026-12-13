# Site frequency spectrum of the Bolthausen–Sznitman coalescent

**Setting.** The Bolthausen–Sznitman coalescent is the $\Lambda$-coalescent with $\Lambda$ uniform on $[0,1]$: when there are $m$ blocks, each particular group of $k\ge2$ of them merges at rate $\lambda_{m,k}=\frac{(k-2)!(m-k)!}{(m-1)!}$ ([merger rates](../../coalescents/merger-rate-volume.md)). For a sample of $n$ genes, its genealogy is driven by random steps $\omega$ ([input measure](../../coalescents/input-measure.md)); let $\ell_{n,b}\in[0,\infty]$ be the [total length of the branches](../site-frequency-spectrum-under-coalescents/family-length.md) that subtend exactly $b$ of the $n$ genes. Under the [infinite-sites model](../../site-frequency-spectrum/poisson-mutation-on-the-kingman-genealogy/branch-mutation-kernel.md) with mutations at rate $\mu>0$ per lineage per unit time (per unit branch length), the number $SFS_{n,b}$ of mutations carried by exactly $b$ genes is, given the genealogy, Poisson with mean $\mu\,\ell_{n,b}$, independently over $b$ ([joint law](../site-frequency-spectrum-under-coalescents/sfs-measure.md)). Let $L_1$, $L_2$, $L_3$, $f_1$ and $G$ be the integrals and functions [$L_1$](l.md), [$L_2$](l-2.md), [$L_3$](l-3.md), [$f_1$](f.md) and [$G$](g.md), in particular

$$L_1(n,b)=\int_0^1\frac{\Gamma(b-p)}{\Gamma(b+1)}\,\frac{\Gamma(n-b+p)}{\Gamma(n-b+1)}\,\frac{dp}{\Gamma(1-p)\Gamma(1+p)},\qquad f_1(u)=\int_0^1u^{-1-p}(1-u)^{p-1}\frac{\sin\pi p}{\pi p}\,dp,\qquad G(x)=\frac{1+e^x}{\pi^2+x^2},$$

and let $c(b_1,b_2)=2$ if $b_1=b_2$ and $1$ otherwise. Expectations of lengths are taken in $[0,\infty]$, so that their finiteness is part of the statement.

**Theorem.**

1. (Exact moments) For $1\le b\le n-1$, $\mathbb E[\ell_{n,b}]=nL_1(n,b)$ and $\mathbb E[SFS_{n,b}]=\mu nL_1(n,b)$. For $1\le b_1\le b_2\le n-1$,

    $$\mathbb E[\ell_{n,b_1}\ell_{n,b_2}]=c(b_1,b_2)\,nL_2(n,b_1,b_2)+nL_3(n,b_1,b_2)\,\mathbf 1\{b_1+b_2\le n\},$$

    $$\operatorname{Cov}(SFS_{n,b_1},SFS_{n,b_2})=\mu^2\big(c(b_1,b_2)\,nL_2(n,b_1,b_2)+nL_3(n,b_1,b_2)\,\mathbf 1\{b_1+b_2\le n\}-n^2L_1(n,b_1)L_1(n,b_2)\big)+\mu nL_1(n,b_1)\,\mathbf 1\{b_1=b_2\}.$$

2. (Asymptotic spectrum) As $n\to\infty$:
   - singletons: $\dfrac{\log n}{n}\,\mathbb E[SFS_{n,1}]\to\mu$;
   - for a sequence $b_n$ with $b_n\ge2$ eventually and $b_n/n\to0$: $\dfrac{b_n(b_n-1)}{n}\log^2\!\Big(\dfrac n{b_n}\Big)\,\mathbb E[SFS_{n,b_n}]\to\mu$;
   - for $u\in(0,1)$ and $b_n/n\to u$: $n\,\mathbb E[SFS_{n,b_n}]\to\mu f_1(u)$.
3. (Law of large numbers) For a sequence $b_n$ with $b_n\ge1$ eventually and $b_n=o(\sqrt n/\log n)$, $SFS_{n,b_n}/\mathbb E[SFS_{n,b_n}]\to1$ in $L^2$.
4. (High-frequency classes) For $n/2<b<n$ and $s\ge0$,

    $$\mathbb P(\ell_{n,b}>s)=\frac{n}{(n-b)\,b\,(b-1)}\int_0^1\frac{\Psi(b-p)-\Psi(1-p)}{\mathrm{Be}(n-b,e^{-s}p)\,\mathrm{Be}(b-1,1-p)}\,dp,$$

    where $\Psi=\Gamma'/\Gamma$ and $\mathrm{Be}(x,y)=\Gamma(x)\Gamma(y)/\Gamma(x+y)$, so that the law of $\ell_{n,b}$ is explicit. For $u\in[\tfrac12,1)$, a sequence $b_n$ with $n/2<b_n<n$ eventually and $b_n/n\to u$, and $\alpha=\log\frac{1-u}{u}$,

    $$\frac n{\log n}\,\mathbb P(\ell_{n,b_n}>0)\to\frac{G(\alpha)}{u(1-u)},$$

    and for every $s\ge0$, $\mathbb P\big((\log n)\,\ell_{n,b_n}>s\,\big|\,\ell_{n,b_n}>0\big)\to G(\alpha-s)/G(\alpha)$.

## Related topics

- [The function $f_1$](f.md): the expected spectrum of the coalescent of an infinite population, $\int_I f_1(u)\,du$ for the branches whose families have asymptotic frequencies in $I \subset (0,1)$ (Theorem 2.1 of the source).

## Sources

- Götz Kersting, Arno Siri-Jégousse, Alejandro H. Wences, "Site Frequency Spectrum of the Bolthausen-Sznitman Coalescent", arXiv:1910.01732 (2019), Theorem 2.1, Corollary 2.2, Theorem 3.1, Corollary 3.2, Theorems 3.4–3.5, Corollary 3.6 (whose limit $\theta$ is a misprint for $1$, since the ratio has mean $1$), Theorem 4.1 and Corollary 4.2, <https://doi.org/10.48550/arXiv.1910.01732> (Theorem 3.1 and Corollary 3.2 there have $c(b_1, b_2) = 1$ also for $b_1 = b_2$; the factor $2$ on the diagonal is derived here); published in *ALEA Latin American Journal of Probability and Mathematical Statistics* 18 (2021), <https://doi.org/10.30757/alea.v18-53>. Locators follow arXiv v1.
