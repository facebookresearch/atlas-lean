# Cophenetic correlation for choosing the number of signatures

Let the number of samples be positive, and at each candidate rank $k$ of a finite range fix a positive number of realized NMF runs, each with entrywise nonnegative signature and exposure matrices. In every run, assign each sample $m$ a component of maximal exposure, with ties resolved by a fixed assignment. Let $\bar C_k$ be the consensus matrix at rank $k$, and let $d_k$ be the cophenetic distances supplied by a completed average-linkage run on the entrywise dissimilarity $1 - \bar C_k$. Then:

- the consensus entries lie in $[0, 1]$;
- the Pearson correlation $\rho(k)$ of the dissimilarities and the cophenetic distances, over the pairs $m < m'$ of samples, is defined exactly when both pair vectors are nonconstant, and then lies in $[-1, 1]$;
- at rank one, or whenever every run assigns all samples to one component, the consensus is entrywise $1$, the dissimilarities and cophenetic distances are $0$, and $\rho(k)$ is undefined;
- the reconstruction error, the mean over the runs of their Frobenius errors, is nonnegative;
- if some rank satisfies the retention criteria (`Retained`), a largest retained rank can be selected.

The statement conditions on the outputs of runs from random initializations; it prescribes neither a solver nor a probability law, and no ultrametric assumption is imposed on the consensus dissimilarity. The finite candidate range and the consecutive-prefix interpretation in `Retained` are formalization choices; `high` and `steep` are parameters because the sources prescribe no numerical thresholds.

## Remarks

Brunet et al. (2004), Methods, "Model Selection" (copy read: the PubMed Central article, <https://pmc.ncbi.nlm.nih.gov/articles/PMC384712/>), describe the method:

> For each run, the sample assignment can be defined by a connectivity matrix $C$ of size $M \times M$, with entry $c_{ij} = 1$ if samples $i$ and $j$ belong to the same cluster, and $c_{ij} = 0$ if they belong to different clusters. We can then compute the consensus matrix, $\bar C$, defined as the average connectivity matrix over many clustering runs.

> If a clustering is stable, we would expect that $C$ will tend not to vary among runs, and that the entries of $\bar C$ will be close to 0 or 1.

> $\rho_k$ is computed as the Pearson correlation of two distance matrices: the first, $I - \bar C$, is the distance between samples induced by the consensus matrix, and the second is the distance between samples induced by the linkage used in the reordering of $\bar C$. In a perfect consensus matrix (all entries = 0 or 1), the cophenetic correlation coefficient equals 1. When the entries are scattered between 0 and 1, the cophenetic correlation coefficient is $<1$.

> We select values of $k$ where the magnitude of the cophenetic correlation coefficient begins to fall

## Sources

- Nik-Zainal S, Alexandrov LB, Wedge DC, et al. Mutational processes molding the genomes of 21 breast cancers. *Cell* 149:979-993 (2012), Extended Experimental Procedures and Figure S2. DOI <https://doi.org/10.1016/j.cell.2012.04.024>. PMCID PMC3414841.
- Brunet JP, Tamayo P, Golub TR, Mesirov JP. Metagenes and molecular pattern discovery using matrix factorization. *PNAS* 101:4164-4169 (2004). DOI <https://doi.org/10.1073/pnas.0308531101>.
