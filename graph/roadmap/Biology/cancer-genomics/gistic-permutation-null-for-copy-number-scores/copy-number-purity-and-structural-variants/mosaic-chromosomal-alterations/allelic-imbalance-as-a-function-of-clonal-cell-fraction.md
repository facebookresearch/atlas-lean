# Allelic imbalance as a function of clonal cell fraction

Consider a heterozygous site whose two homologues carry the alleles $A$ and $B$, and a sample in which a fraction $c$ of cells carries one of three alterations of the site and the other cells are normal: a **loss** of the homologue bearing $B$ ($AB \to A$), a **copy-neutral loss of heterozygosity** (cnLOH), in which the homologue bearing $B$ is replaced by a copy of the one bearing $A$ ($AB \to AA$), or a **gain** of one extra copy of the homologue bearing $A$ ($AB \to AAB$). A normal cell carries one copy of each allele; weighting normal cells by $1 - c$ and altered cells by $c$ gives the mean numbers of copies of $A$ and of $B$ per cell and their total. Under an idealized linear-intensity model, the B-allele frequency (BAF) is the share of the allele copies that are $B$, the allelic imbalance is $|\Delta\mathrm{BAF}| = |\mathrm{BAF} - \tfrac12|$, and the log₂ R ratio is $\mathrm{LRR} = \log_2(\text{total}/2)$. Once the event type is known, the cell fraction read off an imbalance $d$ is $4d/(1 + 2d)$ for a loss, $2d$ for cnLOH and $4d/(1 - 2d)$ for a gain. Then:

1. For $c \in [0, 1]$:

    | Event in the altered cells | copies of $A$ | copies of $B$ | total copies | $\lvert\Delta\mathrm{BAF}\rvert$ |
    |---|---|---|---|---|
    | loss of the $B$ homologue | $1$ | $1-c$ | $2-c$ | $\dfrac{c}{2(2-c)}$ |
    | copy-neutral LOH | $1+c$ | $1-c$ | $2$ | $\dfrac{c}{2}$ |
    | gain of one extra copy of the $A$ homologue | $1+c$ | $1$ | $2+c$ | $\dfrac{c}{2(2+c)}$ |

2. For each event and $c \in [0, 1]$, the BAF is $\tfrac12 - |\Delta\mathrm{BAF}|$ and the share of the allele copies that are $A$ is $\tfrac12 + |\Delta\mathrm{BAF}|$.

3. For each event, $|\Delta\mathrm{BAF}|$ is strictly increasing in $c$ on $[0, 1]$, and $|\Delta\mathrm{BAF}|$ and the LRR vanish at $c = 0$.

4. At $c = 0$, the right derivative of the point $(\mathrm{LRR}, |\Delta\mathrm{BAF}|)$ with respect to $c$ is $\bigl(-1/(2\ln 2),\ 1/4\bigr)$ for a loss, $(0,\ 1/2)$ for cnLOH and $\bigl(1/(2\ln 2),\ 1/4\bigr)$ for a gain: to first order in $c$ the events of each type lie on the line through the origin in that direction, three lines, one per event type.

5. The LRR of cnLOH is $0$ for every $c$.

6. For each event, the point $(\mathrm{LRR}, |\Delta\mathrm{BAF}|)$ tends to the origin as $c$ decreases to $0$.

7. For each event and $c \in [0, 1]$, the cell fraction read off $|\Delta\mathrm{BAF}|$ is $c$.

8. For each event and $c \in [0, 1]$, $|\Delta\mathrm{BAF}|$ is at most that of cnLOH at the same $c$, and for a loss or a gain it is smaller when $0 < c < 1$.

## Remarks

Hence, to first order, detected events plotted by (total-intensity deviation, $|\Delta\mathrm{BAF}|$) fall on three lines through the origin, one per event type. The lines converge as $c \to 0$, so the copy-number state of low-cell-fraction events cannot be called confidently.

No alteration here raises the share of $B$. The two heterozygote BAF bands $\tfrac12 \pm |\Delta\mathrm{BAF}|$ seen in the data are the two orientations of a site: $\tfrac12 - |\Delta\mathrm{BAF}|$ as here, and $\tfrac12 + |\Delta\mathrm{BAF}|$ at a site whose $B$ allele lies on the homologue that is kept or gained, where the roles of the alleles swap.

## Expansion

The table follows by counting allele copies in the mixture: normal cells contribute one $A$ and one $B$; altered cells contribute the post-event counts; weight these by $1-c$ and $c$. For example, under loss the $B$ count is $(1-c)\cdot 1 + c \cdot 0 = 1-c$ and the total is $2-c$, so $\mathrm{BAF} = (1-c)/(2-c)$ and $|\Delta\mathrm{BAF}| = 1/2 - (1-c)/(2-c) = c/(2(2-c))$. Inverting the appropriate row converts a measured imbalance into a clonal cell fraction once the event type is known; this is how cell fractions of detected alterations are estimated. Copy-neutral LOH is the most detectable event per unit cell fraction because it moves one allele's share by $c/2$ without diluting the total.

## Sources

- P.-R. Loh, G. Genovese, R. E. Handsaker, et al., "Insights into clonal haematopoiesis from 8,342 mosaic chromosomal alterations", Nature 559 (2018), Methods ("Detection of mCAs using long-range haplotype phase", copy-number calling and cell-fraction estimation) and Fig. 2a, <https://doi.org/10.1038/s41586-018-0321-x> (PMC6054542).
- K. B. Jacobs et al., "Detectable clonal mosaicism and its relationship to aging and cancer", *Nature Genetics* 44 (2012), 651–658, Supplementary Note, Table 1 (<https://doi.org/10.1038/ng.2270>).
