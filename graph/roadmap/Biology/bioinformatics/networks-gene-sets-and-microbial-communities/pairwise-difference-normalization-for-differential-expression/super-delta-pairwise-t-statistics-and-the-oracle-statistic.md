# Super-delta pairwise t-statistics and the oracle statistic

**Model.** For genes $i = 1,\dots,m$, samples $j$ and groups $a \in \{A, B\}$ of sizes $N_A, N_B$ ($N = N_A + N_B$), log-expression is

$$y^a_{ij} = \mu^a_i + \alpha^a_j + \varepsilon^a_{ij}, \qquad \alpha^a_j \sim N(0,\eta^2), \quad \varepsilon^a_{ij} \overset{iid}{\sim} N(0,\sigma^2),$$

with a per-sample random effect $\alpha^a_j$ shared by all genes, typically $\eta^2 \gg \sigma^2$. The oracle expression is $x^a_{ij} = \mu^a_i + \varepsilon^a_{ij}$, and the hypotheses are $H_0(i): d_i = \mu^A_i - \mu^B_i = 0$.

**Normalization bias.** Global normalization $y^{a,*}_{ij} = y^a_{ij} - \bar y^a_{\cdot j}$ removes $\alpha^a_j$ but gives $E[y^{A,*}_{ij} - y^{B,*}_{ij}] = d_i - (\bar\mu^A - \bar\mu^B)$, biased unless up- and down-regulation balance across genes.

**Super-delta statistics.** For each pair $i \neq i'$, the differences $\delta^a_{ii',j} = y^a_{ij} - y^a_{i'j} = x^a_{ij} - x^a_{i'j}$ are free of $\alpha^a_j$ and have variance $2\sigma^2$. Let $t_{ii'}$ be the pooled two-sample $t$-statistic of $\delta_{ii',\cdot}$ between groups. The oracle statistic is the pooled $t$-statistic $t^*_i$ computed from $x^a_{ij}$.

**Theorem 1.** Assume a common variance $\sigma_i^2 \equiv \sigma^2 > 0$, let $k$ be in the set $S_0$ of non-differentially expressed genes, and let $s_i$ be the pooled sample variance of the oracle expressions $x^a_{ij}$ of gene $i$, so that $t^*_i = (\bar x^A_i - \bar x^B_i) \big/ \sqrt{s_i\,(1/N_A + 1/N_B)}$. Then, as $N \to \infty$, for almost every realization of the noise $\varepsilon_{i\cdot}$ of gene $i$, with each group's samples of a gene being the first terms of one sequence as $N$ grows, the conditional mean of $t_{ik}$ given $\varepsilon_{i\cdot}$ differs from $\sqrt{s_i/(s_i + \sigma^2)}\; t^*_i$ by a remainder that tends to zero; if $d_i = 0$, so does the conditional median, in probability:

$$E(t_{ik} \mid \varepsilon_{i\cdot}) - \sqrt{\frac{s_i}{s_i + \sigma^2}}\; t^*_i \to 0, \qquad \operatorname{Med}(t_{ik} \mid \varepsilon_{i\cdot}) - \sqrt{\frac{s_i}{s_i + \sigma^2}}\; t^*_i \to 0 \quad (d_i = 0),$$

and $\sqrt{s_i/(s_i + \sigma^2)} \to 1/\sqrt 2$ almost surely.

**Representative statistic.** Hence, by the limits derived in the Expansion, for gene $i$ one takes the median-fold-trim median: drop a fraction (e.g. 20%) of the $t_{ii'}$ with largest $|t_{ii'}|$ and set

$$t^{\mathrm{MFTM}}_i = \sqrt 2 \cdot \operatorname{Med}\bigl(t^{\mathrm{trim}}_i\bigr),$$

compute p-values from it, and apply a multiple-testing correction. The gene attaining the trimmed median serves as an empirical housekeeping (pairing) gene for gene $i$.

## Expansion

Two limits follow from Theorem 1; the source states neither. If $d_i \neq 0$ and both group sizes grow, $\lvert t^*_i \rvert \to \infty$ almost surely, so for almost every $\varepsilon_{i\cdot}$

$$\frac{E(t_{ik} \mid \varepsilon_{i\cdot})}{t^*_i} \to \frac{1}{\sqrt 2}.$$

If $d_i = 0$, $t^*_i$ has Student's $t$ law with $N - 2$ degrees of freedom, so it stays bounded in probability, and in probability

$$E(t_{ik} \mid \varepsilon_{i\cdot}) - \frac{t^*_i}{\sqrt 2} \to 0, \qquad \operatorname{Med}(t_{ik} \mid \varepsilon_{i\cdot}) - \frac{t^*_i}{\sqrt 2} \to 0.$$

The source's Theorem 1 (main text, Equations (13) and (14); Additional file 1, Theorem 1.11, Equation (23)) prints these limits as $\frac{1}{\sqrt 2}\, t^*_i + O(N^{-1})$. That rate fails for every target: replacing the factor $\sqrt{s_i/(s_i + \sigma^2)}$ by $1/\sqrt 2$ costs $O_P(N^{-1/2})\, t^*_i$ (issue #15280), an error that is of order $N^{-1/2}$ when $d_i = 0$, and that need not tend to zero when $d_i \neq 0$ (it is bounded in probability, and does not tend to zero while $N_A/N$ stays away from $0$ and $1$).

The source's proof of Lemma 1.10 uses a skewness of order $N^{-1}$ (Proposition 1.9, Equation (18) of Additional file 1), which holds when $t^*_i$ stays bounded; when $d_i \neq 0$ the skewness is of order $N^{-1/2}$, so the median clause is stated here for $d_i = 0$ only.

Pairing with a non-differentially expressed gene $k$ subtracts $x_{kj}$, whose group means agree, so the numerator of $t_{ik}$ estimates $d_i$ without bias while the variance doubles; averaging over many such partners concentrates the statistic at the oracle value scaled by $1/\sqrt 2$, the ratio of standard deviations. Partners that are themselves differentially expressed produce extreme $t_{ik}$; since such genes are a minority, the median, especially after trimming the extremes, is barely affected even when regulation is strongly one-sided, which is where global, quantile and rank normalization inflate type I error. Simulations and microarray data show better error control and power than those normalizations.

## Sources

- Y. Liu, J. Zhang, X. Qiu, "Super-delta: a new differential gene expression analysis procedure with robust data normalization", BMC Bioinformatics 18 (2017) 582, Equations (3)–(14) and Theorem 1, <https://doi.org/10.1186/s12859-017-1992-2>, PMCID PMC5740711. Its Additional file 1, "Justification of the super-delta method", <https://static-content.springer.com/esm/art%3A10.1186%2Fs12859-017-1992-2/MediaObjects/12859_2017_1992_MOESM1_ESM.pdf>: Equation (3) (the oracle statistic), Lemma 1.7 (Equation (10)), Lemma 1.8 and its proof (Equations (11) and (12), with Equation (14)), Proposition 1.9 (Equation (18)), Lemma 1.10 (Equations (19) and (20)), and the strong-law step in the proof of Theorem 1.11, with Equation (23); the factor $\sqrt{s_i/(s_i + \sigma^2)} = (1 + \sigma^2/s_i)^{-1/2}$, with $s_i = (\hat\sigma^p_{\varepsilon,i})^2$ in its notation, is that of the last forms of Equations (11) and (19); Equations (12) and (20) print it as $(1 + s_i/\sigma^2)^{-1/2}$, with the ratio $s_i/\sigma^2$ in place of the $\sigma^2/s_i$ that Equations (10), (11), (14) and (19) give. By the main text's Equation (5), and as the noise of its Equation (3) has mean zero, $E[y^{A,*}_{ij} - y^{B,*}_{ij}] = (\mu^A_i - \bar\mu^A) - (\mu^B_i - \bar\mu^B)$, which is $d_i - (\bar\mu^A - \bar\mu^B)$ by the linearity of the mean; Equation (6) prints the bias with the opposite sign.
