# Shepp–Vardi MLEM multiplicative update

The Shepp–Vardi expectation-maximization algorithm for PET updates each voxel activity multiplicatively by the sensitivity-normalized backprojection of observed-to-expected count ratios.

**Definition.** In the [PET Poisson emission model](pet-poisson-emission-model.md) with nonnegative system matrix $P \in \mathbb{R}_{\ge 0}^{m \times n}$, positive voxel sensitivities $s_j = \sum_{i=1}^m P_{ij} > 0$, and observed counts $y \in \mathbb{N}^m$, let $x^{(k)} \in \mathbb{R}_{\ge 0}^n$ be an iterate such that $(P x^{(k)})_i > 0$ for every detector $i$ with $y_i > 0$. The **Shepp–Vardi MLEM update** defines $x^{(k+1)} \in \mathbb{R}_{\ge 0}^n$ componentwise for $j = 1, \dots, n$ by

$$x_j^{(k+1)} = \frac{x_j^{(k)}}{s_j} \sum_{i : y_i > 0} \frac{P_{ij}\,y_i}{(P x^{(k)})_i}.$$

## Depends on

- [Poisson emission tomography observation model](pet-poisson-emission-model.md)

## Proof depends on

None.

## Sources

- L. A. Shepp and Y. Vardi, "Maximum likelihood reconstruction for emission tomography", *IEEE Transactions on Medical Imaging* 1(2) (1982), 113–122, Section II (multiplicative MLEM update), <https://doi.org/10.1109/TMI.1982.4307558>.
- K. Lange and R. Carson, "EM reconstruction algorithms for emission and transmission tomography", *Journal of Computer Assisted Tomography* 8(2) (1984), 306–316, Section II (complete-data EM derivation), <https://pubmed.ncbi.nlm.nih.gov/6608535/>.
