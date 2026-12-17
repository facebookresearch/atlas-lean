# Phase-free detection of identity-by-descent segments from opposite homozygotes

Let two diploid samples $s_1, s_2$ be genotyped on $C \ge 1$ chromosomes. Chromosome $c$ is a sequence of $n_c \ge 1$ consecutive windows of $64$ biallelic markers, and each [sample](sample.md) records at every marker an [observation](observation.md): an unphased dosage $0$, $1$ or $2$ of allele $1$, or missing. Marker $k$ of chromosome $c$ (window $\lfloor k/64 \rfloor$) has a genetic position $x_c(k)$ in cM, nondecreasing in $k$, and the [genome length](genome-cm.md) $G = \sum_c \big(x_c(64 n_c - 1) - x_c(0)\big)$ is positive. The parameters are a mismatch threshold $t \ge 0$, minimum marker counts $\mu, \mu_2 \in \mathbb N$ and minimum genetic lengths $\ell \ge 0$ and $\ell_2 \ge 0$ (defaults $\ell = 7$ and $\ell_2 = 2$ cM). The IBIS procedure returns, from the two samples, a report with the following properties.

**Mismatch sets.** On each chromosome, for window $i$ let $H^{(a)}_{s,i}$ be the markers where sample $s$ is homozygous for allele $a \in \{0,1\}$, and $M_{s,i}$ those where $s$ is missing. The report's [IBD mismatch set](mismatches.md) and [IBD2 mismatch set](mismatches2.md) of window $i$ are

$$W_i = \big(H^{(0)}_{s_1,i} \cap H^{(1)}_{s_2,i}\big) \cup \big(H^{(1)}_{s_1,i} \cap H^{(0)}_{s_2,i}\big), \qquad W^{(2)}_i = \big(M_{s_1,i} \cup M_{s_2,i}\big)^{c} \cap \Big(\big(H^{(0)}_{s_1,i} \oplus H^{(0)}_{s_2,i}\big) \cup \big(H^{(1)}_{s_1,i} \oplus H^{(1)}_{s_2,i}\big)\Big),$$

with $\oplus$ the symmetric difference. In every window $i < n_c$, a marker lies in $W_i$ exactly when the two observations are not [compatible](compatible.md), that is, neither is missing and no allele is [carried](carries.md) by both genotypes (a dosage carries allele $a$ when it is $1$ or equals $2a$); and it lies in $W^{(2)}_i$ exactly when the observations are not [IBD2-compatible](compatible2.md), that is, neither is missing and they differ.

**Segments.** A segment is a half-open window interval $[u, v)$, with [genetic length](genetic-length.md) $x_c(64v - 1) - x_c(64u)$. On each chromosome, the report's IBD segments are given by a [scan](scan.md) of the sets $W_i$ over the windows $0, \dots, n_c - 1$ with tolerance $1$, threshold $t$ and minimums $\ell, \mu$. A scan from a cursor proceeds as follows:

1. it stops, with no further segment, if every window from the cursor on has a nonempty mismatch set; otherwise it starts at the [first clean window](first-clean.md) $u$ at or after the cursor (the first with an empty mismatch set);
2. it [stops](first-stop.md) at the first window $e > u$ whose mismatch set has more elements than the tolerance, or whose [running mismatch fraction](mismatch-fraction.md) $\sum_{j=u}^{e} |W_j| / \big(64(e + 1 - u)\big)$ exceeds $t$, or at $e$ equal to the end of the range scanned ($n_c$, or $v$ in the IBD2 scans below), every window strictly between $u$ and $e$ passing both tests;
3. it ends the candidate at the [last clean window](last-clean.md) $z$ with $u \le z < e$, and [keeps](keep.md) the candidate $[u, z + 1)$ exactly when its genetic length exceeds $\ell$ and $64(z + 1 - u)$ exceeds $\mu$, both strictly;
4. it continues from the cursor $e + 1$, with at most $n_c$ candidates in all.

The report's IBD2 segments of a chromosome are the segments found, for each retained IBD segment $[u, v)$ in turn, by a scan of the sets $W^{(2)}_i$ from the cursor $u$ over the windows below $v$, with tolerance $2$, threshold $t$ and minimums $\ell_2, \mu_2$. The IBD2 segments are thus called only inside retained IBD segments, and the report's IBD1 markers are those covered by IBD segments and not by IBD2 segments. These conditions make up the [chromosome specification](chromosome-specification.md).

**Classification.** Summing genetic lengths of segments over all chromosomes, let $L$ and $L_2$ be the total lengths of the IBD and IBD2 segments. The report sets

$$k^{(2)} = \frac{L_2}{G}, \qquad k^{(1)} = \frac{L - L_2}{G}, \qquad \hat\varphi = \tfrac14 k^{(1)} + \tfrac12 k^{(2)},$$

adds the [short-segment correction](short-segment-correction.md) $0.00138$ to obtain $\hat\varphi' = \hat\varphi + 0.00138$, assigns [degree](kingdegree.md) $d$ exactly when $d \ge 1$ and $\hat\varphi' \in [2^{-d-3/2}, 2^{-d-1/2})$, and marks the pair as duplicates or monozygotic twins exactly when $\hat\varphi' \ge 2^{-3/2}$.

**Gene-drop soundness.** The [specification](specification.md) also includes [gene-drop soundness](gene-drop-sound.md): in the [gene-dropping model](../../../quantitative-genetics/gene-dropping-and-identity-by-descent/ibd-model.md) on any pedigree, with allele frequency $p \in (0, 1)$, the model genotypes of two individuals are compatible whenever some haplotype of one and some haplotype of the other descend from the same founder haplotype, and are equal whenever both haplotypes of each descend, in some order, from the same founder haplotypes.

The threshold and the marker minimums are user parameters, and all $64$ markers of a window enter the denominator of the running fraction, missing ones included. The correction $0.00138$ is the source's rounded value, not an exact equality, and the detected coverage is not asserted to equal the pedigree kinship.

## Remarks

The source's claims beyond the statement above. On IBD2: "when run with IBD2 detection enabled, IBIS performs analyses for both general IBD and IBD2 side by side, tracking ongoing potential segments for each" and "IBIS also infers regions of IBD that flank an inferred IBD2 segment as IBD1 regardless of their length, as the IBD2 segment lends support to their being real" (Material and Methods, "Detecting IBD1 and IBD2 Segments"); the statement above calls IBD2 only inside retained IBD segments instead. On segment length: "We have found that while the algorithm is likely to falsely infer segments <7 cM long, the segments ≥7 cM long that IBIS detects between relatives are typically real" (Material and Methods, opening paragraphs). On the correction: "This represents one-quarter of the size of the interval KING uses to classify sixth degree relatives" and "Our empirical results in both simulated and real data suggest that this is an effective way to account for missing segments" (Material and Methods, "Relatedness Classification").

## Sources

- D. N. Seidman, S. A. Shenoy, M. Kim, R. Babu, I. G. Woods, T. D. Dyer, D. M. Lehman, J. E. Curran, R. Duggirala, J. Blangero and A. L. Williams, "Rapid, phase-free detection of long identity-by-descent segments enables effective relationship classification", The American Journal of Human Genetics 106 (2020), 453–466, Material and Methods ("Algorithm Overview" with Equation 1, "Detecting IBD1 and IBD2 Segments" with Equation 2, and "Relatedness Classification"), <https://doi.org/10.1016/j.ajhg.2020.02.012> (PMC7118564).
- A. Manichaikul, J. C. Mychaleckyj, S. S. Rich, K. Daly, M. Sale and W.-M. Chen, "Robust relationship inference in genome-wide association studies", Bioinformatics 26 (2010), 2867–2873, <https://doi.org/10.1093/bioinformatics/btq559>.
