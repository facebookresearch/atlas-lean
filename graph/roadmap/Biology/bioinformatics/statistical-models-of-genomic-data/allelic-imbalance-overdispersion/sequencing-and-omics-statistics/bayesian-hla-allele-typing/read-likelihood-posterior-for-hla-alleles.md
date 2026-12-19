# Read-likelihood posterior for HLA allele typing

Let $\mathcal{A}$ be a finite set of candidate alleles (possibly empty), let $f : \mathcal{A} \to \mathbb{R}$ be prior weights, with no sign or normalisation required, let $d_1, \dots, d_{N_T} \in \mathbb{N}$ be the insert lengths of a calibration run, and let $r_1, \dots, r_N$ be a finite list of read pairs, repetitions counted; the list need not be restricted to pairs that align to some candidate. Bases are taken from $\{A, C, G, T\}$.

- A **read end** of length $n \ge 0$ has an observed base $b_i$ and a real Phred quality $q_i \ge 0$ at each position $i = 1, \dots, n$.
- A **read pair** $r$ has two ends, of lengths $n_1$ and $n_2$, an insert length $d_r \in \mathbb{N}$, and, for each candidate $a \in \mathcal{A}$, either no alignment or one alignment: a vector $x \in \{A, C, G, T\}^{n_1}$ of reference bases for the first end and a vector $y \in \{A, C, G, T\}^{n_2}$ for the second, in the orientation of the observed calls.

For a quality $q \ge 0$ let $\varepsilon(q) = 10^{-q/10}$. The probability $\alpha_q(x, b)$ of observing base $b$ where the aligned reference base is $x$ is the sum, over a sequencing-error indicator that equals $1$ with probability $\varepsilon(q)$ and $0$ with probability $1 - \varepsilon(q)$, of the probability of the call given the indicator: without an error the call is $x$, and an error gives each of the three other bases with probability $1/3$. So $\alpha_q(x, b) = 1 - \varepsilon(q)$ if $b = x$ and $\alpha_q(x, b) = \varepsilon(q)/3$ otherwise ([Emission eq](../../emission-eq.md)). The likelihood of an end with bases $b_i$ and qualities $q_i$ at reference bases $x$ is $L(x) = \prod_{i=1}^{n} \alpha_{q_i}(x_i, b_i)$, which is $1$ for an empty end. The empirical insert frequency of a length $d$ is $\hat P(d) = \#\{l \le N_T : d_l = d\} / N_T$, and $\hat P(d) = 0$ for every $d$ when the run is empty ($N_T = 0$, division by zero giving zero).

The likelihood of a read pair $r$ with ends of lengths $n_1, n_2$ under a candidate $a$ is

$$P(r \mid a) = \begin{cases} L_1(x)\, L_2(y)\, \hat P(d_r) & \text{if } r \text{ has the alignment } (x, y) \text{ to } a, \\ \left(10^{-9.3}/3\right)^{n_1 + n_2} & \text{if } r \text{ has no alignment to } a, \end{cases}$$

where $L_1$ and $L_2$ are the likelihoods of its first and second ends; an unaligned pair gets no insert factor. The likelihood of the reads under $a$ is $L_a = \prod_{k=1}^{N} P(r_k \mid a)$, one factor per list entry, which is $1$ for an empty list. The **read-likelihood posterior** is the function on single candidate alleles

$$\pi(a) = \frac{f_a\, L_a}{Z}, \qquad Z = \sum_{b \in \mathcal{A}} f_b\, L_b,$$

normalised over the finite candidate set $\mathcal{A}$; when $Z = 0$, $\pi(a) = 0$ for every $a$. This is the Bayes update of [Finite posterior](../../../../../../Probability/bayesian-statistics/bayes-updating-and-posterior-consistency-for-fin/finite-posterior/finite-posterior.md) with prior weights $f$ and likelihood weights $a \mapsto L_a$. It is a probability vector on $\mathcal{A}$ when every $f_a \ge 0$ and $Z > 0$ ([Posterior nonneg](../../posterior-nonneg.md), [Sum posterior](../../sum-posterior.md)). For $Z > 0$, a candidate maximises $\pi$ exactly when it maximises $f_a L_a$ ([Is Max On posterior iff](../../is-max-on-posterior-iff.md)); the logarithm of $\pi(a)$ is stated in [Log posterior](../../log-posterior.md).

## Remarks

The source's claims beyond the statement above. Shukla et al. (2015), Online Methods, "POLYSOLVER allele database creation": "To maximally retrieve true HLA reads, we constructed a full length genomic reference library of known HLA alleles (6597 unique entries) based on the Multiple Sequence Alignment (MSA) files provided in the IMGT database" and "Finally the full length genomic sequence of each allele was imputed by assembling exons from the cDNA imputation step and introns from the gDNA imputation." Online Methods, "Allele inference": "The posterior probability calculations for alleles corresponding to each HLA gene (A, B or C) are performed separately as described below", with "$N$ ≡ # reads aligning to at least one allele", "$N_A$ ≡ # alleles corresponding to the HLA gene", "$N_m$ ≡ # reads aligning to allele $a_m$", "$f_m$ ≡ population based prior probability of allele m" and "$e_i$ ≡ probability that the sequenced base i is an error", $e_i = 10^{-q_i/10}$. "Let us say that a given read pair $r_k$ does in fact derive from an allele $a_m$ and their sequence relationship allowing for miscalls in the sequencing process is accurately captured in the alignment. Let $Y_{Ai}$, $Y_{Ci}$, $Y_{Gi}$ and $Y_{Ti}$ denote random variables corresponding to observing bases A, C, G and T respectively at position i in read pair $r_k$ in it's alignment to allele $a_m$. Then $Y_{Ai}, Y_{Ci}, Y_{Gi}, Y_{Ti} \sim \text{Multinomial}(n = 1; \alpha_{Ai}, \alpha_{Ci}, \alpha_{Gi}, \alpha_{Ti})$ where $\alpha_{Bi} = 1 - e_i$ if reference base at position i in $a_m$ is B $= e_i/3$ otherwise". "For a given read pair $r_k$, the empirical insert size distribution can be used to estimate the probability of observing the insert length $d_k$ as"

$$P(D = d_k) = \frac{\sum_{l=1}^{N_T} I(d_l = d_k)}{N_T}$$

"Assuming positional independence of quality scores, and independence of generated reads and their insert sizes, the probability of observing $r_k$ given allele $a_m$ is then"

$$P(r_k \mid a_m) = \begin{cases} \prod_{i=1}^{l_{k1}} \alpha_i \prod_{j=1}^{l_{k2}} \alpha_j \cdot P(D = d_k) & \text{if } r_k \text{ aligns to } a_m \\ s_k & \text{otherwise} \end{cases}$$

"where $s_k$ corresponds to the lowest theoretical probability achievable for read pair $r'_k$ with perfect base qualities and segment lengths equal to those of $r_k$. Since 93 is the maximum achievable base quality under Illumina 1.8+ format, $s_k$ is computed as"

$$s_k = (l_{k1} + l_{k2}) \cdot \log \frac{10^{-9.3}}{3} \approx -23 \cdot (l_{k1} + l_{k2})$$

[Log unaligned penalty](../../log-unaligned-penalty.md) states the logarithm of the fallback above. "The posterior probability of allele $a_m$ using all reads that align to it is given by"

$$P(a_m \mid r_1, r_2, \dots, r_N) = \frac{\prod_{k=1}^{N} P(r_k \mid a_m) \cdot f_m}{\prod_{k=1}^{N} P(r_k)}$$

"Log transformation of the above equation yields"

$$L_m = \sum_{k=1}^{N_m} \sum_{i=1}^{l_{k1}} \log \alpha_i + \sum_{k=1}^{N_m} \sum_{j=1}^{l_{k2}} \log \alpha_j + \sum_{k=1}^{N_m} \log P(D = d_k) + (N - N_m)\, s_k + \log f_m - \sum_{k=1}^{N} \log P(r_k)$$

"Note that the terms $N \cdot s_k$ and $\sum_{k=1}^{N} \log P(r_k)$ are constants for all alleles and can be ignored. The first allele is inferred as the one that maximizes the posterior probability."

$$a_w = \arg\max_{a_m} L_m$$

"To infer the second allele we had to handle the fact that different alleles are very similar to each other, including the winning allele. Therefore, we weight reads aligning to multiple alleles according to the likelihood of reads with respect to the different alleles by applying a heuristic strategy. For a given allele $a_m$, the likelihood $l_{mk}$ of a read $r_k$ that also mapped to the winning allele $a_w$ with likelihood $l_{wk}$ was weighted by a factor equal to $l_{mk}/(l_{mk} + l_{wk})$. Consequently, reads mapping exclusively to $a_m$ with respect to $a_w$ were assigned a weight of 1. The read insert size and allele prior probability components were preserved from the first allele inference step. The second winner at each locus was identified as the allele with the maximal reevaluated score." [Share Log Score](../../share-log-score.md) and [Second Score eq](../../second-score-eq.md) state second-pass scores, and [Q93 fallback and likelihood-share second pass for HLA allele typing](../../read-likelihood-fallback-and-share-secon.md) and [Exists allele Call](../../exists-allele-call.md) state calls by two successive maximisations.

Online Methods, "Ethnicity inference and prior probability estimation": "4-digit allele frequencies for different ethnicities were calculated by taking a sample-size weighted average of all relevant population studies in the Allele Frequency Net Database". Results, "Inference of class I HLA alleles using POLYSOLVER": "inference of the HLA alleles using a two-step Bayesian classification approach" and "Inference of the two alleles for each HLA gene was based on a Bayesian calculation that takes into account the base qualities of aligned reads, observed insert sizes, as well as the ethnicity-dependent prior probabilities of each allele". Introduction: "The human reference genome, however, has a single sequence for each HLA gene and would likely misrepresent the true alleles in the individual, thereby causing suboptimal alignments." Online Methods, "Pre- and post-processing steps for HLA mutation detection": "Prior to detection of somatic changes using Mutect and Strelka by comparison of tumor and normal HLA reads aligned to POLYSOLVER-inferred HLA alleles, the following changes and filters were implemented".

## Sources

- S. A. Shukla, M. S. Rooney, M. Rajasagi, G. Tiao, P. M. Dixon, M. S. Lawrence et al., "Comprehensive analysis of cancer-associated somatic mutations in class I HLA genes", Nature Biotechnology 33(11) (2015) 1152–1158, Online Methods "POLYSOLVER allele database creation", "Allele inference", "Ethnicity inference and prior probability estimation" and "Pre- and post-processing steps for HLA mutation detection", Results "Inference of class I HLA alleles using POLYSOLVER", and the introduction, <https://doi.org/10.1038/nbt.3344>, PMCID PMC4747795.
