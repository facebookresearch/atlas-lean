# Power-law calibration of cell-type enrichment scores

Let $A \in \mathbb{R}^{C \times N}$, with $N \ge 1$, hold raw enrichment scores of $C$ cell types in $N$ bulk expression samples, where $A_{ij}$ is the average, over the gene signatures assigned to cell type $i$, of the single-sample gene-set enrichment scores of sample $j$. For each cell type $i$ fix three constants: a power $P_i$, a slope $V_{1,i}$ and a scale $V_{2,i}$, positive in the source. The calibrated score is

$$T_{ij} = \frac{\bigl((A_{ij} - \min_{k} A_{ik})/\kappa\bigr)^{P_i}}{V_{1,i}\, V_{2,i}}, \qquad 1 \le i \le C,\ 1 \le j \le N,$$

with the divisor $\kappa = 5000$ by default. The definition accepts any real constants and any real $\kappa$, with Lean's conventions: $x/0 = 0$, which covers $\kappa = 0$ and $V_{1,i}V_{2,i} = 0$; for $\kappa > 0$ the base is nonnegative, with $0^0 = 1$ and $0^p = 0$ for $p \ne 0$; for $\kappa < 0$ the real power of a negative base $x$ is $x^p = e^{p \log|x|}\cos(\pi p)$. The constants are inputs of the definition; the source learns them from synthetic mixtures, and the remarks quote its procedure.

## Remarks

The source's claims beyond the statement above. Aran, Hu and Butte, Methods, "Learning parameters for raw score transformation": "We noticed two problems with the raw scores: ssGSEA scores have different distributions between different signatures and a score from signatures cannot thus be compared with a score from another signature. In addition, in sequencing-based data, the association between the underlying levels of the cell type was not linearly associated with the score." and "We then fit a power function to the scores corresponding to abundances of 0.8 to 25.6%. We used this range because we are mostly interested in identifying cell types with low abundance, and above that the function exponential increase may interfere with precise fitting."

Aran, Hu and Butte, Methods, "Learning the spillover compensation reference matrix": "We first generated a synthetic mixture set, where each mixture contains 25% of each of the cell types (median expression) and 75% of a “control” cell type, as in the previous section. We then calculated raw cell type scores and transformed them using the learned coefficients as explained above. We combined all sequencing-based data sources together by using the average scores, and completed the matrix to be 64 × 64 by adding columns from cell types that are not present in any of the sequencing-based data using the microarray reference matrix. We then normalized each row of cell type scores by dividing it by the diagonal (denoted as $K$; in the spillover matrix rows are cell type scores and columns are cell type samples). The diagonal, before the normalization, is also used for calibration (denoted as $V_2$)."

Aran, Hu and Butte, Methods, "Calculating scores for a mixture", step (3): "Different P, $V_1$, and $V_2$ are used for sequencing-based and microarray-based datasets."

Aran, Hu and Butte, Background: "Using in silico mixtures, we transform the enrichment scores to a linear scale". Results, "Spillover compensation between closely related cell types": "We found that the transformed scores showed resemblance to the known fractions of the cell types in simulations, thus enabling comparison of scores across cell types, and not just across samples (Additional file 2: Figure S5)."

## Sources

- D. Aran, Z. Hu, A. J. Butte, "xCell: digitally portraying the tissue cellular heterogeneity landscape", Genome Biology 18 (2017) 220, Background; Results, "Spillover compensation between closely related cell types"; Methods, "Learning parameters for raw score transformation", "Learning the spillover compensation reference matrix" and "Calculating scores for a mixture", step (3). <https://doi.org/10.1186/s13059-017-1349-1> (PMC5688663)
