# Power-law calibration of cell-type enrichment scores

Let $A \in \mathbb{R}^{C \times N}$ hold raw enrichment scores of $C$ cell types in $N$ bulk expression samples, where $A_{ij}$ is the average, over the gene signatures assigned to cell type $i$, of the single-sample gene-set enrichment scores of sample $j$. Raw scores of different cell types are not on a common scale, and in sequencing data they are not linear in the underlying abundance. For each cell type $i$ fix three learned constants: a power $P_i > 0$, a slope $V_{1,i} > 0$ and a scale $V_{2,i} > 0$. The calibrated score is

$$T_{ij} = \frac{\bigl((A_{ij} - \min_{k} A_{ik})/5000\bigr)^{P_i}}{V_{1,i}\, V_{2,i}}, \qquad 1 \le i \le C,\ 1 \le j \le N.$$

The constants are learned from synthetic mixtures in which cell type $i$ is present at known fractions $f$ against a control cell type:

1. shift the scores so the lowest mixture fraction scores $0$ and divide by $5000$;
2. fit a power function to the shifted scores $s(f)$ over the low-abundance range $0.8\% \le f \le 25.6\%$ and average the fitted power coefficient across reference data sources, giving $P_i$;
3. regress the power-adjusted scores $s^{P_i}$ linearly on $f$ and take the slope as $V_{1,i}$;
4. take $V_{2,i}$ as the diagonal entry, before normalization, of the spillover matrix: the score of cell type $i$, shifted, divided by $5000$, raised to $P_i$ and divided by $V_{1,i}$, in mixtures of $25\%$ cell type $i$ and $75\%$ control, averaged over the reference data sources.

## Remarks

**The source's version.** Aran, Hu and Butte, Methods, "Learning parameters for raw score transformation": they found that the raw scores had two problems: the distribution of ssGSEA scores varies from one signature to another, so scores from two distinct signatures are not comparable; and for sequencing-based data the score did not depend linearly on the true level of the cell type. They then fitted the scores for abundances from 0.8 to 25.6% with a power function, a range chosen because their main interest is in detecting cell types of low abundance and because, above it, the function grows exponentially, which may spoil a precise fit.

Aran, Hu and Butte, Methods, "Learning the spillover compensation reference matrix": as in the section before, they first built a set of synthetic mixtures, each mixture with 25% of each cell type (median expression), the other 75% being a control cell type; they then computed the raw scores of the cell types, then transformed these with the coefficients learned as above; they merged every sequencing-based source by averaging their scores and filled the matrix up to 64 × 64 with columns, taken from the microarray reference matrix, for the cell types absent from every sequencing-based dataset; finally they normalized the rows of cell type scores, dividing each by the diagonal, which gives $K$ (a spillover matrix has cell type scores as rows and cell type samples as columns), and the diagonal taken before this normalization is also used, as $V_2$, for calibration.

Aran, Hu and Butte, Methods, "Calculating scores for a mixture", step (3): the P, $V_1$ and $V_2$ used for microarray-based datasets differ from those applied to sequencing-based ones.

Aran, Hu and Butte, Background: in silico mixtures serve to put enrichment scores on a linear scale. Results, "Spillover compensation between closely related cell types": in simulations, scores after transformation resembled the known cell-type fractions, so that scores can be compared between cell types and not only between one sample and another (Additional file 2: Figure S5).

## Sources

- D. Aran, Z. Hu, A. J. Butte, "xCell: digitally portraying the tissue cellular heterogeneity landscape", Genome Biology 18 (2017) 220, Background; Results, "Spillover compensation between closely related cell types"; Methods, "Learning parameters for raw score transformation", "Learning the spillover compensation reference matrix" and "Calculating scores for a mixture", step (3). <https://doi.org/10.1186/s13059-017-1349-1> (PMC5688663)
