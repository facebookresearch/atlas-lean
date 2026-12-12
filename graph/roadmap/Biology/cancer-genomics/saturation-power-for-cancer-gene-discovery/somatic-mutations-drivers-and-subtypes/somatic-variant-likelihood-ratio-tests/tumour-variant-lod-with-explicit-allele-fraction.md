# Tumour variant log-odds score with an explicit allele fraction

Fix a genomic site with reference allele $r \in \{A, C, G, T\}$ covered by $d$ tumour reads. Read $i$ has called base $b_i$, Phred quality $q_i \ge 0$ and base-call error probability $e_i = 10^{-q_i/10}$. For a candidate alternate allele $m \ne r$ and an allele fraction $f \in [0,1]$, the model $M^m_f$ says that a fraction $f$ of the DNA molecules carry $m$, and that every base call is wrong with probability $e_i$, a wrong call being each of the three other bases with probability $e_i/3$. Assuming independent errors across reads,

$$L[M^m_f] = \prod_{i=1}^{d} P(b_i \mid e_i, r, m, f), \qquad
P(b_i \mid e_i, r, m, f) = \begin{cases}
f\,\dfrac{e_i}{3} + (1-f)(1-e_i), & b_i = r,\\[4pt]
f(1-e_i) + (1-f)\,\dfrac{e_i}{3}, & b_i = m,\\[4pt]
\dfrac{e_i}{3}, & \text{otherwise.}
\end{cases}$$

The reference (noise-only) model is $M_0 = M^m_0$. To guard against cross-sample contamination at level $f_{\mathrm{cont}} \in [0,1]$, $M_0$ is replaced by $M^m_{f_{\mathrm{cont}}}$. Write $M_{\mathrm{base}}$ for the model that is used, $M_0$ by default. The tumour log-odds score is

$$\mathrm{LOD}_T(m, f) = \log_{10}\frac{L[M^m_f]}{L[M_{\mathrm{base}}]} .$$

When $L[M^m_f] = 0 < L[M_{\mathrm{base}}]$ the score is $-\infty$, when $L[M_{\mathrm{base}}] = 0 < L[M^m_f]$ it is $+\infty$, and when both likelihoods are $0$ it is undefined. No prior odds enter the score.

Its further properties have pages of their own: [the mass of one call](../../call-mass-eq.md), [the sum of the likelihoods](../../sum-likelihood.md), [positivity of the likelihood](../../likelihood-pos.md), [the posterior-odds threshold](../../posterior-odds-iff.md) with its [default value](../../default-threshold.md) and [rounding](../../default-threshold-bounds.md), [the best plug-in score over the alternate alleles](../../le-best-plug-in-lod-iff.md) and [the probability of reaching the sensitivity cutoff](../../probability-reaching-cutoff.md).

## Expansion

Bayes' rule gives posterior odds $= \dfrac{L[M^m_f]}{L[M_{\mathrm{base}}]} \cdot \dfrac{P(m,f)}{1-P(m,f)}$; taking $\log_{10}$ and moving the prior odds to the right gives $\theta_T$. Modelling $f$ explicitly, instead of fixing a heterozygous diploid fraction $f = 1/2$, keeps power for subclonal mutations and impure samples, where the true fraction is far below $1/2$. The per-read likelihood is the two-component mixture of "molecule carries $m$" and "molecule carries $r$", each followed by the symmetric error channel. Because the score assumes independent errors and correct read placement, it predicts sensitivity well but underestimates the false-positive rate. That is why the full caller adds artifact filters and a panel of normals after this test.

## Sources

- K. Cibulskis, M. S. Lawrence, S. L. Carter, et al., "Sensitive detection of somatic point mutations in impure and heterogeneous cancer samples", Nature Biotechnology 31 (2013), Online Methods ("Variant detection", "Sensitivity calculation"), <https://doi.org/10.1038/nbt.2514> (PMC3833702).
