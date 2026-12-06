# Expected runtime and recoverability of k-mer seed-chain-extend

**Model.** Let $S = x_1 \cdots x_{n+k-1}$ be a uniformly random string of i.i.d. letters over the DNA alphabet ($\sigma = 4$), and let $S'$ be a copy of its substring $S[p+1..p+m+k-1]$, with each character independently substituted by a different letter with probability $\theta$ (no indels). Index the positions of $S'$ by their homologous positions $p+1, \dots, p+m+k-1$ on $S$; then $S$ and $S'$ contain $n$ and $m$ $k$-mers. Seed-chain-extend takes the $k$-mers as seeds and forms *anchors* $(i, j)$, meaning that the $k$-mers of $S$ and $S'$ starting at positions $i$ and $j$ are equal. A *chain* is a sequence of anchors $C = ((i_1,j_1),\dots,(i_u,j_u))$ with $i_\ell < i_{\ell+1}$ and $j_\ell < j_{\ell+1}$ for all $\ell$ (consecutive anchors may overlap), and its linear-gap score is

$$\mathrm{score}(C) = u - \zeta\big[(i_u - i_1) + (j_u - j_1)\big]$$

for a gap parameter $\zeta > 0$; an *optimal chain* maximizes this score. Extension fills the gaps between consecutive chained anchors by quadratic-time dynamic programming, without extending past the ends of the chain, so the base pairs a chain can align are

$$\mathrm{Align}(C) = \bigcup_{\ell=1}^{u}\{(i_\ell + t,\ j_\ell + t) : 0 \le t \le k-1\} \ \cup\ \bigcup_{\ell=1}^{u-1}[i_\ell + k\,..\,i_{\ell+1} - 1] \times [j_\ell + k\,..\,j_{\ell+1} - 1],$$

where a gap rectangle is empty when the anchors overlap. With the homologous diagonal $D_H = \{(x, x) : p+1 \le x \le p+|S'|\}$, the *recoverability* of $C$ is

$$R(C) = \frac{|\mathrm{Align}(C) \cap D_H|}{|S'|},$$

the fraction of homologous base pairs lying in regions the chain can align.

**Theorem.** Assume $\theta < 0.206$, set $\alpha = -\log_4(1 - \theta)$, choose $C > \frac{2}{1 - 2\alpha}$, and assume $m = \Omega(n^{2C\alpha + \epsilon})$ and $m < n$ for some $\epsilon > 0$, with the longer string already seeded. Take $k = C\log_4 n$ (so $4^k = n^C$ and $(1-\theta)^k = n^{-C\alpha}$) and the gap parameter

$$\zeta = \frac{1}{6\,g(n)}, \qquad g(n) = \frac{50}{8}\,C\,\log_4(n)\,\ln(n)\,n^{C\alpha}.$$

Then

- the expected extension time is $O(m\, n^{C\alpha}\log n)$;
- the expected optimal chaining time is $O(m\, n^{-C\alpha}\log m)$;
- the expected recoverability of any optimal chain is at least $1 - O(1/\sqrt m)$.

Since $C\alpha$ can be taken arbitrarily close to $\frac{2\alpha}{1 - 2\alpha} < 2.43\,\theta$, the total expected time is $O(m\, n^{2.43\theta}\log n)$: nearly $O(m \log n)$ for modest divergence, far below the $\Theta(mn)$ of full dynamic programming, while still recovering almost all homologous bases.

## Expansion

A homologous $k$-mer survives mutation with probability $(1-\theta)^k = n^{-C\alpha}$, so long anchor-free gaps are rare and extension of a gap of length $\ell$ costs $O(\ell^2)$; summing over the geometric-like gap distribution gives the $n^{C\alpha}$ factor. Spurious anchors arise from random $k$-mer matches with probability about $4^{-k} = n^{-C}$ per pair, which is negligible for $C$ large; second-moment bounds on the dependent sums of homologous and spurious anchor counts control both the chaining work and the chance that an optimal chain uses spurious anchors. The constraint $\theta < 0.206$ is equivalent to $\alpha < 1/6$, needed to make the conditions on $C$ compatible.

Statement prerequisites:

- [The k-mers of a string](../../../../sequencing-and-genome-assembly/de-bruijn-graph-genome-assembly/kmers.md)

## Sources

- J. Shaw and Y. W. Yu, "Proving sequence aligners can guarantee accuracy in almost O(m log n) time through an average-case analysis of the seed-chain-extend heuristic", *Genome Research* (2023), Results (mutation model, modeling seed-chain-extend), Theorem 1 and its proof (Theorem 6, Corollary 3, Lemmas 7–9). <https://doi.org/10.1101/gr.277637.122> (PMC10538486)
