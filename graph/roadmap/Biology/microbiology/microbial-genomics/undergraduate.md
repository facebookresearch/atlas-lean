# Microbial genomics: reading a family-incidence table

A third pond sample can add a family that neither of the first two recorded. It cannot add a family to the set recorded in both. This undergraduate course asks what those changes measure, starting with an invented table rather than with sequences.

**Entry.** Undergraduate microbiology, finite sets, elementary counting and probability. **Exit.** Specify a sampling unit and denominator; compute observed richness, prevalence and overlap; update a union and intersection; explain why a zero is not evidence of true absence without a detection assumption. These are the entry skills for the [graduate course](graduate.md).

## 1. Decide what one row means

One row is one distinct environmental site-visit, not one organism, read or replicate measurement. Fix a finite list of anonymous family labels and use it for every row. An entry is one if the family was recorded at least once at that visit, zero if not recorded. Every cell in the exercise was assessed: an unassessed cell would be missing, not zero. Nothing in this table identifies a site or represents a real organism.

| Site-visit | u | v | w | x |
|---|---:|---:|---:|---:|
| A | 1 | 1 | 0 | 0 |
| B | 0 | 1 | 1 | 0 |
| C | 0 | 1 | 0 | 1 |

For $N>0$ comparable rows, let $S_i$ be the set of labels recorded in row $i$. The **observed prevalence** of $f$ is $d_f/N$, where $d_f$ counts the rows whose sets contain $f$. Count down each column: the four prevalences are $1/3,1,1/3,1/3$. They need not sum to one: several families can be recorded in the same row. By contrast, the proportions of an abundance composition do sum to one.

**Exercise: change the grain.** Replace A and B by one row that records a label if either did. Together with C there are now two rows; the prevalence of u changes from $1/3$ to $1/2$, though there is no new detection. Prove the [general accounting rule for pooling](pooled-prevalence.md). Observed prevalence travels with its denominator.

## 2. Measure diversity within and between rows

Use the sets from unit 1. Here **within-sample diversity** means observed family richness $|S_i|$, not an abundance-weighted index. **Between-sample overlap** may be reported as a count $|S_i\cap S_j|$ or, when the union is nonempty, as Jaccard similarity $|S_i\cap S_j|/|S_i\cup S_j|$. The count asks “how many?”; the ratio asks “what fraction of the combined list?”

Each row has richness two. A and B share just v; their overlap is one and their Jaccard similarity is $1/3$. Check without listing the union: the sum of the two row richnesses counts every shared family twice, so subtract one from four to obtain three. This also explains why equal richness does not imply equal composition. For two empty rows the ratio is undefined here, not evidence of perfect agreement. See Gotelli and Chao, [*Measuring and Estimating Species Richness, Species Diversity, and Biotic Similarity from Sampling Data*](https://www.uvm.edu/~ngotelli/manuscriptpdfs/Gotelli_Chao_Encyclopedia_2013.pdf), “Glossary” and the classic pairwise Jaccard formula (shared divided by pooled richness). The objects counted here are labels, not species.

## 3. Audit a measurement claim

Unit 1 counts across rows. An abundance proportion instead compares quantities *within* a row: for nonnegative amounts $a_j$ with positive total, $r_j=a_j/\sum_h a_h$. Multiplying every amount by the same positive factor leaves all $r_j$ unchanged. The vectors $(1,3)$ and $(10,30)$ both give $(1/4,3/4)$ but their totals are four and forty. An incidence row retains even less: it does not give the proportions. Use the [Atlas compositional measurement guide](../microbiology-reading-guide.md) and [companion measurement models](../../bioinformatics/statistical-models-of-genomic-data/compositional-and-microbiome-data/README.md), not a count-to-burden conversion. Gloor et al. (2017), [§1, Figure 1B–C](https://www.frontiersin.org/journals/microbiology/articles/10.3389/fmicb.2017.02224/full), illustrates the lost scale.

**Remove a hypothesis.** Under perfect detection whenever truly present, a recorded zero rules out presence. Without that hypothesis, “absent” and “present but missed” both give zero. Construct two latent tables for B: keep its observed row unchanged, but let u be absent in one world and present but missed in the other. No statistic of this table distinguishes those worlds. This is the distinction in MacKenzie et al. (2002), [abstract and pp. 2249–2250](https://www.sfu.ca/~lmgonigl/materials-qm/papers/mackenzie-2002-2248.pdf).

## 4. Capstone: what did C add?

Start with units 1–3. For a **nonempty** set of rows $T$, the observed pan is the union of the $S_i$ for $i\in T$; the observed core is their intersection. Their sizes count families recorded at least once and families recorded in every selected row, respectively. Audit a report in the order A, B, C:

| Rows used | Pan set | Pan size | Core set | Core size |
|---|---|---:|---|---:|
| A | u, v | 2 | u, v | 2 |
| A, B | u, v, w | 3 | v | 1 |
| A, B, C | u, v, w, x | 4 | v | 1 |

B adds w and removes u from the core; C adds x and removes nothing from the core. To prove the direction in every table, adding a row preserves each old witness of “at least one”; satisfying “every row” now requires one more test. The pan increment is exactly the number of labels in the new row but not the old union. It can be zero: a distinct visit with exactly A's labels adds no new label after A. Read the [canonical curve statement](../../bioinformatics/sequencing-and-genome-assembly/variant-edges-in-bidirected-pangenome-graphs/metagenomics-pan-genomes-and-variant-calling/pan-genome-and-core-genome-curves/monotone-antitone-increment.md). Report these as counts of observed families, not counts of organisms at the pond.

**Frontier: empirical, not an open theorem.** In a particular nonpathogenic environmental collection, how many site-visits with an unrecorded label actually contained it? MacKenzie et al. (2002, above) distinguish occupancy and detection. A single observed incidence table cannot answer. Independently calibrated detection probabilities or suitable aggregate repeat-observation histories, with stable occupancy over repeats and a justified detection model, could estimate a missed fraction with uncertainty; they would not certify the truth of every zero.

## Course anchors

The Rutgers [2017–2019 undergraduate catalog](https://catalogs.rutgers.edu/generated/nb-ug_1719/pg926.html) describes 11:680:480 *Microbial Genetics and Genomics* and 11:680:491 *Microbial Ecology and Diversity*. The [fall 2025 syllabus for 491](https://dbm.rutgers.edu/sites/default/files/2025-07/16-682-572.pdf), lectures 22–24, motivates the community and environmental sampling units. This route takes their observational questions only. The [Harvard DBMI research-area page](https://dbmi.hms.harvard.edu/research-areas/microbial-genomics) identifies the field, not the syllabus or the source of a counting theorem.
