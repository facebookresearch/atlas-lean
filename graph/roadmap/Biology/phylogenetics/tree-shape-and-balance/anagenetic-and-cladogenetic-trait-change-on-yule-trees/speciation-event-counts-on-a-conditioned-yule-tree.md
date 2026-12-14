# Speciation event counts on a conditioned Yule tree

**Setting.** Let a Yule (pure-birth) tree with rate $\lambda$ be conditioned to have $n$ extant tips. Define

- $\Upsilon$: the number of speciation events on the lineage from the origin of the tree to a uniformly chosen tip (its depth in edges);
- $\upsilon$: the number of speciation events from the origin to the most recent common ancestor of two uniformly chosen distinct tips, excluding that ancestor.

Both are topological and do not depend on $\lambda$. Write $H_n=\sum_{i=1}^n 1/i$, $H_{n,2}=\sum_{i=1}^n 1/i^2$ and

$$b_{n,y}=\frac{1}{y+1}\cdot\frac{2}{y+2}\cdots\frac{n}{y+n}=\frac{\Gamma(n+1)\Gamma(y+1)}{\Gamma(n+y+1)}\qquad(y>-1).$$

**Lemma 2.1.** The two sampled tips coalesce at the $k$-th speciation event (counting forward) with probability

$$\pi_{k,n}=\frac{2(n+1)}{(n-1)(k+1)(k+2)}, \qquad k=1,\dots,n-1.$$

**Theorem 2.1.** For $s>0$,

$$\mathbb{E}\bigl[s^{\Upsilon}\bigr]=\frac{1}{n\,b_{n-1,2s-1}},$$

and, for $n\ge 2$,

$$\mathbb{E}\bigl[s^{\upsilon}\bigr]=\frac{1}{(n-1)(3-2s)}\Bigl((n+1)-\frac{2}{n\,b_{n-1,2s-1}}\Bigr)\quad(s\neq 3/2), \qquad \mathbb{E}\bigl[(3/2)^{\upsilon}\bigr]=\frac{n+1}{n-1}\Bigl(H_{n+1}-\frac{3}{2}\Bigr).$$

The value at $s=3/2$ is the limit $s\to3/2$ of the general formula; for $n=3$ it is $7/6$.

**Moments.**

$$\mathbb{E}[\Upsilon]=2H_n-2, \qquad \mathbb{E}[\upsilon]=\frac{4(n-H_n)}{n-1}-2\to 2,$$

$$\operatorname{Var}[\Upsilon]=2\bigl(H_n-1-2(H_{n,2}-1)\bigr)\sim 2\ln n,$$

$$\operatorname{Var}[\upsilon]=6-\frac{8(n+1)}{(n-1)^2}(H_n-1)^2-\frac{4(H_n-1)}{n-1}+\frac{8(H_{n,2}-1)}{n-1}\to 6.$$

If each speciation event is independently marked with probability $p$, the marked counts have means $p\,\mathbb{E}[\Upsilon]$ and $p\,\mathbb{E}[\upsilon]$. The expected total area $\sum_{i<j}d(i,j)$ of the tree, with $d$ the edge-count distance, is $2n(n+1)H_n-4n^2\sim 2n^2\ln n$.

One way to see the removable value is to sum over tips and over **ordered, distinct** tip
pairs before normalizing. Let $T_n(s)$ and $P_n(s)$ be the expected sums of $s$ raised to
the respective counts. When one of the $n$ leaves splits, its two daughters each gain one
event. Each old pair involving that leaf is duplicated with the same shared count; the
two orders of the new sister pair each contribute $s^d$, where $d$ is the old parent's depth:
the new split is their MRCA, so it is not counted. Thus

$$n T_{n+1}=(n-1+2s)T_n,\qquad nP_{n+1}=(n+2)P_n+2T_n.$$

At $s=3/2$ the first recurrence gives $T_n=n(n+1)/2$. Dividing the second by
$n(n+1)(n+2)$ gives increments $1/(n+2)$ for $P_n/[n(n+1)]$, starting from zero at
$n=1$. The resulting sum is $P_n/[n(n+1)]=H_{n+1}-3/2$. For $n\ge2$ the pair PGF
is $P_n/[n(n-1)]$, so the harmonic sum must be **multiplied** by $(n+1)/(n-1)$.
For instance, at two tips the only pair has no event before its MRCA and its PGF is one.

## Remarks

The source's claims beyond the statement above. For $s=3/2$ and $n\ge 2$, Theorem 2.1, eq. (11) of the source (arXiv:1305.2378, Section 2.2) prints $\mathbb{E}[s^{\upsilon}]=\frac{2(n+1)}{n-1}\left(H_{n+1}-\frac{5}{3}\right)$. The statement above corrects this printed case.

## Sources

- Krzysztof Bartoszek, "Quantifying the effects of anagenetic and cladogenetic evolution", arXiv:1305.2378 (2013), Section 2 (Lemma 2.1, the derivations of the means, Theorem 2.1, the variance formulas and the connection to total tree area), Appendix A (proof of Theorem 2.1), <https://doi.org/10.48550/arXiv.1305.2378>. Published version: Mathematical Biosciences 254 (2014), 42–57, <https://doi.org/10.1016/j.mbs.2014.06.002>; locators above refer to the arXiv version.
