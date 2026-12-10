# Shifted Hill circuit model

For genes indexed by $\iota$ with regulator sets $\mathcal R_i$, basal production rates $g_i$, degradation rates $k_i$, maximal fold changes $\lambda_{ji}$, thresholds $x^0_{ji}$ and Hill coefficients $n_{ji} \in \mathbb{N}$, the vector field of the shifted Hill circuit sends a state $X : \iota \to \mathbb{R}$ to

$$\Bigl(g_i \prod_{j \in \mathcal R_i} H^S_{ji}(X_j) \;-\; k_i X_i\Bigr)_{i \in \iota}, \qquad H^S_{ji}(x) \;=\; \lambda_{ji} + \frac{1 - \lambda_{ji}}{1 + (x/x^0_{ji})^{n_{ji}}},$$

where $x/x^0_{ji}$ is $0$ when $x^0_{ji} = 0$.

Its bounds, invariant box and equilibria are stated in [Bounds, invariant box and equilibria of a shifted Hill circuit](shifted-hill-invariant-box.md).

## Sources

- B. Huang, M. Lu, D. Jia, E. Ben-Jacob, H. Levine, J. N. Onuchic, "Interrogating the topological robustness of gene regulatory circuits by randomization", *PLoS Computational Biology* 13(3) (2017) e1005456, Methods (Equations (1)–(2), parameter randomization, the half-functional rule) and Results, "RACIPE as an unbiased method to predict robust gene states for a gene circuit", <https://doi.org/10.1371/journal.pcbi.1005456> (PMC5391964). The source defines the model and makes no claim about invariant or attracting regions.
