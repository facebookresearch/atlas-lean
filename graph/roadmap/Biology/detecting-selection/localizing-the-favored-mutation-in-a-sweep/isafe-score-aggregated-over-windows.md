# iSAFE score aggregated over windows

Represent $n$ sampled haplotypes by a binary matrix $R$ with one row per haplotype and one
column per site of a region, in genomic order. An entry is $1$ for the derived allele and $0$
for the ancestral allele. Cover a region spanning several megabases by a set $W$ of overlapping
windows of a fixed size. Akbari et al. use $300$ segregating sites per window with $50\%$ overlap.
In each window choose one site with the highest
[SAFE score](safe-score-from-haplotype-allele-frequency-scores.md) in that window, allowing
any choice in a tie. Let $S_1$ be the set of chosen sites, counting a site chosen in several
windows just once.

For a site $e$ and window $w$, compute $\mathrm{SAFE}_w(e)$ from the columns of $R$ in
$w\cup\{e\}$, in genomic order. This inserts $e$ only if it is not already in $w$.
Put $\Psi_{e,w}=\max\{\mathrm{SAFE}_w(e),0\}$. The selected sites determine the window
weights $\alpha(w)$, but **every** site $e$ in the region, including those outside $S_1$,
gets an **iSAFE score**:

$$
\alpha(w) = \frac{\sum_{u \in S_1} \Psi_{u,w}}{\sum_{w' \in W} \sum_{u \in S_1} \Psi_{u,w'}},
\qquad \mathrm{iSAFE}(e) = \sum_{w \in W} \Psi_{e,w}\,\alpha(w).
$$

The formula takes $W$ and $S_1$ as inputs. It also accepts arbitrary sets of sites as windows
and any set $S_1$. On a general binary matrix, no columns are filtered out. If no rows or all
rows carry the derived allele at $e$ (including an empty sample), the missing SAFE score
contributes $\Psi_{e,w}=0$. Empty sums and division by zero give zero. In particular, if $W$
or $S_1$ is empty or all selected contributions vanish, every iSAFE score is zero.

## Remarks

The source's claims beyond the statement above.

Akbari et al. rank mutations by iSAFE. To address fixation or near fixation, they compare a
mutation's target frequency $D_T$ with its derived allele frequencies $D_{NT}(k)$ in non-target
populations $k$. When $D_T>0.9$ and $\mathrm{MDDAF}=D_T-\min_k D_{NT}(k)$ exceeds a calibrated
cutoff ($0.78$ in their human demographic model), they add random outgroup samples to make up
$10\%$ of the combined sample. This is a choice of input data, not part of the weighted sum
(Online Methods, pp. 7–8, equations (5)–(6)).

Akbari et al. describe the expected effect of a shared genealogy, not a guarantee about any
one sample (Online Methods, pp. 5–7). The normalization discussed below presupposes a positive
weight denominator. The authors use neutral simulations for the significance calculation
(pp. 7 and 9) and report the comparison with the composite of multiple signals (CMS) on p. 8
and in Fig. 3a.

## Expansion

Recombination gives different windows different genealogies. Inserted into a window whose genealogy matches its own, the favored mutation separates the window's carrier haplotypes (with elevated HAF scores) from non-carriers and gets a high SAFE score; a non-favored mutation inserted into an unrelated window does not. Windows in the sweep's shoulders, which share the favored mutation's genealogy, therefore receive high weights $\alpha(w)$, and summing $\Psi_{e,w}$ with these weights lets the shoulders vote for the favored mutation instead of diluting it. Since $\alpha$ sums to one, iSAFE scores are normalized and comparable across samples, but they are not derived from a likelihood, so significance is assessed against neutral simulations. On simulated $5$ Mb regions under a human demographic model the favored mutation was ranked within the top $20$ in $94\%$ of cases, versus $35\%$ for the composite of multiple signals (CMS).

## Sources

- A. Akbari, J. J. Vitti, A. Iranmehr, M. Bakhtiari, P. C. Sabeti, S. Mirarab and V. Bafna,
  *Identifying the Favored Mutation in a Positive Selective Sweep*, Nature Methods 15 (2018),
  279–282, [author manuscript PMC6231406, version 1](https://pmc.ncbi.nlm.nih.gov/articles/PMC6231406/),
  Online Methods, pp. 5–9, especially equations (4)–(6), and Fig. 3a. The conventions for
  missing scores and zero denominators are extensions of the paper's formulas.
