# GRAIL weighted connection statistic and its Poisson–gamma null

Let a genome contain $N$ genes, and for each candidate gene $g$ let a permutation of the genes give their similarity ranks to $g$, numbered from $1$ to $N$ (in GRAIL these come from correlations of averaged inverse-document-frequency-weighted word vectors of the genes' abstract references). Let a query region and $N_{\mathrm{SEED}}$ seed regions be nonempty sets of genes, seed region $s$ containing $n_s$ genes; $N_{\mathrm{SEED}}$ counts all given seed regions, including those that share a gene with the query and are excluded from its scoring. For a gene $g$ of the query and each seed region $s$ sharing no gene with the query, let $R_{g,s}$ be the smallest rank to $g$ among the genes of $s$, and

$$p_{g,s} = 1 - \Big(1 - \frac{R_{g,s}}{N}\Big)^{n_s} \in (0, 1].$$

Fix a threshold $0 < p_f < 1$ ($0.1$ in GRAIL). Region $s$ is connected to $g$ when $p_{g,s} < p_f$, and then carries the weight $w_{g,s} = -\log(p_{g,s}/p_f) \ge 0$; the weighted count is $c_g = \sum_{s \text{ connected}} w_{g,s} \ge 0$.

The source calls unrelated seed p-values approximately uniform and the hit count approximately Poisson; the statements below are exact identities in its continuous-rank and Poissonized approximating models, not an exact law for finite genomic ranks or an approximation bound. In the continuous-rank model, for $n \ge 1$ independent ranks $u_1, \dots, u_n$ uniform on $[0,1]$, the corrected minimum $1 - (1 - \min_i u_i)^n$ is uniform on $[0,1]$. In the Poissonized model, the hit count $K$ is Poisson with mean $\mu = N_{\mathrm{SEED}}\,p_f$, independent of marks $u_1, u_2, \dots$ that are independent and uniform on $[0,1]$; the $i$-th connected region has p-value $p_f u_i$ and weight $-\log u_i$, and the null weighted count is $C = \sum_{i \le K} (-\log u_i)$, with $C = 0$ when $K = 0$. For each $k \ge 1$ with $\mathbb P(K = k) > 0$, given $K = k$ the $k$ weights are independent standard exponentials and $C$ has the gamma law of shape $k$ and rate $1$, whose upper tail at $c > 0$ is $e^{-c}\sum_{j=0}^{k-1} c^j/j!$. The p-value at a score $c$ is $\mathbb P(C \ge c)$ in this model, and for $c > 0$

$$\mathbb P(C \ge c) = \sum_{k \ge 1} e^{-\mu}\frac{\mu^k}{k!}\; e^{-c}\sum_{j=0}^{k-1}\frac{c^j}{j!};$$

the p-value of gene $g$ is $p_g = \mathbb P(C \ge c_g)$. A query region with $n_q$ genes receives the p-value $1 - (1 - \min_g p_g)^{n_q}$, and a gene attaining $\min_g p_g$ is its candidate.

## Remarks

The source's claims beyond the statement above.

"Simulations on random groups of SNPs demonstrate that the *ptext* values approximately estimate Type I error rates, being approximately uniformly distributed under the null hypothesis (see Figure S1). However, we recommend the use of careful simulations or controls rather than actual theoretical *p*-values to reinforce the significance of GRAIL's findings – as we do in the examples below." (Raychaudhuri et al. 2009, Results, "Summary of statistical approach")

## Sources

- S. Raychaudhuri, R. M. Plenge, E. J. Rossin, A. C. Y. Ng, International Schizophrenia Consortium, S. M. Purcell, et al., "Identifying relationships among genomic disease regions: predicting genes at pathogenic SNP associations and rare deletions", PLoS Genetics 5 (2009), e1000534, <https://doi.org/10.1371/journal.pgen.1000534> (PMC2694358), Methods "Scoring regions for functional relatedness" (Steps 1–4) and "Assessing gene relatedness with text-based similarity".
