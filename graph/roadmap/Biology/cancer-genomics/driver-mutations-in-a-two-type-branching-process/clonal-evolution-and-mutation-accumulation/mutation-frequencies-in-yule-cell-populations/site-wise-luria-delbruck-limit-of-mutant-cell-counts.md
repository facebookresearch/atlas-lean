# Site-wise Luria–Delbrück limit of mutant cell counts

**Model.** Start with one cell; cells divide independently at rate $1$ (Yule process). Genomes are elements of $\mathcal{G}=\mathcal{N}^{\mathcal{S}}$ with nucleotides $\mathcal{N}=\{A,C,G,T\}$ and a finite site set $\mathcal{S}$. At each division, independently over sites $i\in\mathcal{S}$ and over the two daughters, the daughter's nucleotide at site $i$ equals the parent's with probability $1-\mu$ and equals each of the three other nucleotides with probability $\mu/3$. Let $\sigma_n$ be the first time the population has $n$ cells, and let $B_i^{n,\mu}$ be the number of cells alive at $\sigma_n$ whose nucleotide at site $i$ differs from the initial cell's.

The **Luria–Delbrück distribution with parameter $c \ge 0$** is the law of $B=\sum_{k=1}^{K}Y_k$, with $K\sim\mathrm{Poisson}(c)$ independent of i.i.d. $Y_k$ satisfying $\mathbb{P}[Y_k=j]=1/(j(j+1))$, $j\ge1$.

**Theorem.** Let $\theta \ge 0$ and let $\mu = \mu_n \in [0, 1]$ with $n\mu_n\to\theta$ as $n\to\infty$. Then, for every initial genome, $(B_i^{n,\mu_n})_{i\in\mathcal{S}}\to(B_i)_{i\in\mathcal{S}}$ in distribution as $n \to \infty$, where the $B_i$ are i.i.d. Luria–Delbrück with parameter $2\theta$. So different sites are asymptotically independent.

## Remarks

The source's claims beyond the statement above. Other pages state them as follows.

- *Law of large numbers.* If in addition the number of sites tends to infinity with $n$, the empirical distribution $\frac{1}{|\mathcal{S}|}\sum_{i\in\mathcal{S}}\delta_{B_i^{n,\mu_n}}$ converges in probability, in the weak topology on probability measures on $\{0,1,2,\dots\}$, to the Luria–Delbrück distribution with parameter $2\theta$ ([law of large numbers for the site frequency spectrum](../../tendsto-site-frequency-spectrum.md)), so the across-genome histogram of mutant counts estimates the per-site law.
- The Luria–Delbrück distribution with parameter $c$ has generating function $\mathbb{E}z^B=(1-z)^{c(z^{-1}-1)}$ for $0 < z < 1$ ([its generating function](../../has-sum-luria-delbruck-pgf.md)).

The source also states the power-law tail of the Luria–Delbrück distribution: "Lemma 3.1. $\lim_{m\to\infty} m\,\mathbb{P}[B \ge m] = c$." (Section 3.1.)

## Sources

- D. Cheek, T. Antal, "Genetic composition of an exponentially growing cell population", arXiv:1905.12355 (2019), Section 2 (model), Section 3.1 (Lemma 3.1), Theorems 4.1 and 4.3, <https://doi.org/10.48550/arXiv.1905.12355>.
