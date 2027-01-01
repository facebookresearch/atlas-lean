# Expected number of pre-existing resistant cells in a birth–death tumour

Start a linear birth–death process with one drug-sensitive cell at time $0$. Each cell divides at rate $b$ and dies at rate $d$, where $0 \le d < b$. Write $r=b-d$. At each sensitive division, independently, one daughter becomes resistant with probability $u$. Resistant cells have the same rates before treatment and never revert. Only the probability interpretation requires $0 \le u \le 1$; the first-order formulas below allow any real coefficient $u$.

Let $S(t)$ count [sensitive cells](../../sensitive-count.md) with mutations suppressed, and let $Z(t)$ count descendants alive at age $t$ in a clone started by one cell, including the founder if still alive. An infinite count is assigned the value zero. For $t \ge 0$ the [mutation-free sensitive mean](../../integral-sensitive-count.md) and the [one-founder clone mean](../../../../branching-and-phenotype-structured-tumour-models/phenotype-structured-models-of-tumour-evolution/part-02/integral-pop-size.md) are both $e^{rt}$. The **first-order resistant burden** uses this mutation-free mean for the influx of new clones, not the sensitive mean after mutation. Its [inflow integral](../../integral-mutation-inflow.md) is

$$B(t)=\int_0^t u b\,\mathbb E[S(s)]\,\mathbb E[Z(t-s)]\,ds=\int_0^t u b\,e^{rs}e^{r(t-s)}\,ds=u b t e^{rt}.$$

For a real target size $M \ge 1$, set $T=(\ln M)/r$. This is a deterministic time, not a first hitting time. Then

$$\mathbb E[S(T)]=M,\qquad B(T)=\frac{u b M\ln M}{b-d}=\frac{u M\ln M}{1-d/b}.$$

Thus the naive estimate $uM$ is multiplied by $\ln M/(1-d/b)$. At $M=1$ both $T$ and $B(T)$ are zero. The companion comparison `naive_lt_firstOrderBurden_iff` states that for $u>0$, $B(T)>uM$ if and only if $M>e^{1-d/b}$.

## Remarks

The source's claims beyond the statement above.

Diaz et al. used this birth–death framework with $b \approx 0.25$ and $d \approx 0.18$ per day (net growth $0.069$, estimated from circulating tumour DNA kinetics) to reject, for each of 16 lesions, the hypothesis that the KRAS mutations detected during anti-EGFR therapy were absent at its start, and estimated that a lesion of $10^9$ cells is expected to carry about $3{,}200$ cells resistant through mutation at one of 42 candidate nucleotides; with a per-site mutation rate of order $10^{-9}$ per division the formula above gives a value of this order.

## Sources

- L. A. Diaz Jr, R. T. Williams, J. Wu, et al., "The molecular evolution of acquired resistance to targeted EGFR blockade in colorectal cancers", Nature 486 (2012), 537–540, <https://doi.org/10.1038/nature11219> (PMC3436069), main text on mathematical modelling of pre-existing KRAS mutations.
- Y. Iwasa, M. A. Nowak, F. Michor, "Evolution of resistance during clonal expansion", Genetics 172 (2006), 2557–2566, <https://doi.org/10.1534/genetics.105.049791>.
