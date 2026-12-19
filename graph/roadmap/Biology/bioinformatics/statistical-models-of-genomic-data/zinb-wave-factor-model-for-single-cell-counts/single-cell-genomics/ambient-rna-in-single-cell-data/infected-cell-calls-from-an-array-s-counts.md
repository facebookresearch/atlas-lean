# Infected-cell calls from an array's counts

This is the infected-cell calling procedure of Kotliar et al. (2020), stated as a definition; it is not a theorem.

**Input.** A finite set $J$ of genes and a subset $V \subseteq J$ of viral genes; a finite set $S$ of barcodes of one array, with transcript counts $X_{bj} \in \mathbb{N}$ for $b \in S$ and $j \in J$; a cutoff $m \in \mathbb{N}$; a set $C \subseteq S$ of barcodes taken as cells; a number $K \in \mathbb{N}$ of programs and a matrix $G = (G_{kj})$, $1 \le k \le K$, $j \in J$, with real entries $G_{kj} \ge 0$; and a level $f \in \mathbb{R}$. All of these, $m$ and $G$ included, are part of the input; the Remarks quote how the source chooses $m$, $G$ and $f$.

**Estimates.**

- The [empty barcodes](empty-barcodes.md) are the barcodes $b \in S$ with $\sum_{j \in J} X_{bj} < m$.
- $P = (P_j)_{j \in J}$ is the [ambient profile](ambient-profile.md) of the counts $X$ on $S$ with cutoff $m$: the proportion of the empty barcodes' transcripts that is assigned to each gene, and $P = 0$ when the empty barcodes hold no transcript.
- $E = \sum_{j \in V} P_j$ is the [viral share of the ambient RNA](viral-share.md).
- $\tilde G_1, \dots, \tilde G_K, \tilde G_{K+1}$ are the [programs with the ambient profile appended](augmented-programs.md): $\tilde G_k$ is the row $(G_{kj})_{j \in J}$ and $\tilde G_{K+1}$ is $P$, each divided by the sum of its entries, and the zero row when that sum is $0$.
- For each cell $c \in C$, $u_c = (u_{c1}, \dots, u_{c,K+1})$ is a [usage fit](is-usage-fit.md) of these rows to the count vector $X_c = (X_{cj})_{j \in J}$: $u_c \ge 0$, and $u_c$ minimizes

    $$\sum_{j \in J} \Bigl(X_{cj} - \sum_{k=1}^{K+1} u_k \tilde G_{kj}\Bigr)^2$$

    over all $u = (u_1, \dots, u_{K+1}) \ge 0$. The chosen fits $(u_c)_{c \in C}$ are part of the input, and the calls below depend on that choice.
- $A_c$ is the [ambient fraction](ambient-fraction.md) of $u_c$: $u_{c,K+1} / \sum_{k=1}^{K+1} u_{ck}$, and $0$ when that sum is $0$.
- $N_c = \sum_{j \in J} X_{cj}$ is the total count of cell $c$, and $x_c = \sum_{j \in V} X_{cj}$ its viral count.

**Call.** Cell $c \in C$ is called infected at level $f$ when $x_c > T_c$, where $T_c$ is the [infection threshold](infection-threshold.md) for $N_c$ trials, success probability $p_c = E A_c$ and level $f$: with $r_c$ the least $r \in \mathbb{N}$ such that

$$\sum_{i=r}^{N_c} \binom{N_c}{i} p_c^{\,i} (1 - p_c)^{N_c - i} \le f,$$

and $r_c = 0$ when there is no such $r$, $T_c = r_c - 1$ when $r_c \ge 1$ and $T_c = 0$ when $r_c = 0$. This is the [infected-cell call](is-infected-call.md) for $N_c$, $E$, $A_c$, $f$ and the count $x_c$.

The definition fixes no probability model. With $E$ and $A_c$ computed from the same counts as above, $A_c$ from a fit to all of $X_c$, viral genes included, so that the counts making up $x_c$ also enter the success probability $E A_c$ that $x_c$ is tested against, it states no bound on the probability that an uninfected cell is called; [Calls control the false-positive rate of every cell](measure-real-is-infected-call-le.md) bounds that probability by $f$ for fixed numbers $E$ and $A$ with $EA \in [0, 1]$, a level $f \ge 0$, and a viral count whose law is $\mathrm{Binomial}(N, EA)$.

## Remarks

The source's claims beyond the statement above. Kotliar et al. write: "Our infection detection model assumes that EBOV reads assigned to a cell are either due to true viral RNAs inside that cell, or due to ‘ambient’ extracellular EBOV RNA (Fleming et al., 2019; Young and Behjati, 2018) in the sample that, by chance, are captured in a well of the Seq-Well array along with the cell. Our null model for how many EBOV reads would be expected in a cell by chance therefore depends on two main parameters which we estimate from the data: (1) what proportion of ambient RNAs in a sample are due to EBOV, and (2) what proportion of a cell’s expression profile is due to ambient RNA." (STAR Methods, Method Details, "Detection of EBOV infected cells", first paragraph). On the cutoff: "We consider all cell barcodes with fewer than 50 transcripts detected to be empty wells" (same section, step 1). On the programs: "We run cNMF as published to obtain the $G_{kg}$ GEP matrix." (same section, step 2). On the level: "For each cell, we determine a threshold, $T_c$, for the number of EBOV transcripts required to call that cell infected while keeping the false positive rate below $f$, a user specified threshold ($f$ = 0.01 in all of our analyses)." and "Where $F$ is the inverse survival function of the Binomial distribution with event probability $p$ and $N$ trials. We identify cells with $>T_c$ reads as infected." (same section, step 3). On the negative control: "As an experimental negative control to test our statistical model, we spiked Madin-Darby canine kidney (MDCK) cells, constituting ∼5% of the total sample, into a subset of PBMC samples (Table S1) from EVD NHPs immediately before scRNA-Seq. As MDCKs were not exposed to EBOV, viral reads in these transcriptomes should be due to ambient RNA contamination (Russell et al., 2019)." (STAR Methods, Method Details, "Seq-Well"). The source gives no derivation that the false-positive rate stays below $f$, in particular when $E$ and $A_c$ are estimated from the array's counts.

## Depends on

- [Empty barcodes](empty-barcodes.md)
- [Ambient profile](ambient-profile.md)
- [Viral share of the ambient RNA](viral-share.md)
- [Programs with the ambient profile appended](augmented-programs.md)
- [Usage fit of a cell](is-usage-fit.md)
- [Ambient fraction of a cell](ambient-fraction.md)
- [Infection threshold](infection-threshold.md)
- [Infected-cell call](is-infected-call.md)

## Sources

- D. Kotliar, A. E. Lin, J. Logue et al., "Single-cell profiling of Ebola virus disease in vivo reveals viral and host dynamics", Cell 183 (2020) 1383–1401.e19, <https://doi.org/10.1016/j.cell.2020.10.002>, PMCID PMC7707107. STAR Methods, Method Details: "Detection of EBOV infected cells" (steps 1–3) and "Seq-Well".
