# Constant relative mutability test for recent gene acquisition

**Setting.** Let $\mathrm{corr}, \mathrm{corr}^{-1} : \mathbb{R} \to \mathbb{R}$ be two functions. In the source's model, $\mathrm{corr}$ maps the expected Hamming distance of two aligned sequences (the expected fraction of differing sites) to the expected number of substitutions per site, and $\mathrm{corr}^{-1}$ is the inverse correction. For example, the Jukes–Cantor correction is $\mathrm{corr}(h) = -\frac34 \ln(1 - \frac43 h)$ for $0 \le h < 3/4$.

Let $T$ be a measurable space (evolutionary time). Assume that genes $g$ and $w$ have **constant relative mutability** with ratio $\rho \in \mathbb{R}$: their rates $r_g, r_w : T \to \mathbb{R}$ satisfy $r_g(t) = \rho\, r_w(t)$ at every $t \in T$. A path between two sequences is a measure $\nu$ on $T$. The distance of a gene $x$ along it is $\int r_x \, d\nu$, taken to be zero if the rate is not integrable. A Hamming distance of $x$ along $\nu$ is a real number $h_x$ with $\mathrm{corr}(h_x) = \int r_x \, d\nu$.

Let $\nu_R$ be the path between two reference organisms $R_1, R_2$ and $\nu_S$ the path between two strains $S_1, S_2$. For $x \in \{g,w\}$ and $X \in \{R,S\}$, take fixed Hamming distances $h_x(X)$ along these paths, so $\mathrm{corr}(h_x(X)) = \int r_x \, d\nu_X$. Assume $\mathrm{corr}(h_w(R)) \ne 0$. The only inverse condition required is $\mathrm{corr}^{-1}(\mathrm{corr}(h_g(S))) = h_g(S)$. For the Jukes–Cantor correction and $\mathrm{corr}^{-1}(d) = \frac34 (1 - e^{-4d/3})$, this holds whenever $h_g(S) < 3/4$. Set

$$\delta_g(S) = \frac{\mathrm{corr}(h_g(R))}{\mathrm{corr}(h_w(R))}\, \mathrm{corr}(h_w(S)).$$

Let $n$ be a nonnegative integer. On a probability space, let $D_1, \dots, D_n$ be independent, almost everywhere measurable real functions with values in $[0, 1]$ almost surely and common mean $h_g(S)$. For instance, in the model of independent, identically distributed sites under vertical descent, $D_i$ indicates whether the strains' copies of $g$ differ at site $i$. Let $\hat h_g(S) = \frac1n \sum_i D_i$ be the observed Hamming distance, with $\hat h_g(S) = 0$ when $n = 0$.

**Theorem.** Under these assumptions:

1. if $\rho \ne 0$, then for every measure $\nu$ on $T$ and every $h$ with $\mathrm{corr}(h) = \int r_g \, d\nu$, the distance of $w$ along $\nu$ is $\int r_w \, d\nu = \mathrm{corr}(h) / \rho$;
2. for independent, almost everywhere measurable real functions $E_1, \dots, E_n$ on the same probability space with values in $[0, 1]$ almost surely and common mean $h$, and $\hat h = \frac1n \sum_i E_i$ (with $\hat h = 0$ when $n = 0$), $\Pr(|h - \hat h| > \varepsilon) \le 2 e^{-2 n \varepsilon^2}$ for every $\varepsilon \ge 0$;
3. $\Pr\big(|\hat h_g(S) - \mathrm{corr}^{-1}(\delta_g(S))| > \varepsilon\big) \le 2 e^{-2 n \varepsilon^2}$ for every $\varepsilon \ge 0$;
4. for every $\delta_r > 0$ and $n \ge 1$, the probability that $|\hat h_g(S) - \mathrm{corr}^{-1}(\delta_g(S))| > \sqrt{\ln(2/\delta_r)/(2n)}$ is at most $\delta_r$, where $\sqrt x = 0$ for $x \le 0$.

For $n = 0$ the bounds in items 2 and 3 read $\Pr(\cdot) \le 2$ and hold trivially.

## Remarks

The source's claims beyond the statement above. Sevillya, Adato and Snir use the three observed Hamming distances in place of $h_g(R), h_w(R), h_w(S)$ to estimate $\delta_g(S)$, when the corrections and ratio are defined. They compare the observed strain distance for $g$ with the inverse correction of this plug-in estimate (Theorem 1 and Corollary 3, equations (11)–(12)). The bounds above are for fixed Hamming distances and do not control the error from estimating them this way. For the Jukes–Cantor example, the source's finite correction uses $0 \le h < 3/4$ (equations (13)–(14)).

## Sources

- [G. Sevillya, O. Adato and S. Snir, *Detecting horizontal gene transfer: a probabilistic approach* (BMC Genomics 21 (Suppl 1), 2020, 106, Definition 1, Observation 3 (Eqs (7)–(8)), Lemma 2 (Eqs (9)–(10)), Theorem 1 (Eq (11)) and Corollary 3)](<https://bmcgenomics.biomedcentral.com/articles/10.1186/s12864-019-6395-5>). The bounds here are derived for exact proportionality of the rates, abstract paths and corrections, and independent bounded variables in place of the indicators of differences at individual sites. Items 3 and 4 concern fixed distances, not the source's plug-in test.
