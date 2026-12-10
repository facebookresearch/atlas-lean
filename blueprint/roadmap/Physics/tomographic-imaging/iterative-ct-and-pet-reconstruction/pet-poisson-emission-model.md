# Poisson emission tomography observation model

In positron emission tomography (PET), photon coincidence counts across detector tubes are modeled as independent Poisson random variables whose means depend linearly on the nonnegative voxel radiotracer activity vector.

**Definition.** Let $n, m \ge 1$ be the numbers of emission voxels and detector pairs, and let $P \in \mathbb{R}_{\ge 0}^{m \times n}$ be a nonnegative system matrix whose entries $P_{ij}$ represent the detection probability that an emission in voxel $j$ is recorded by detector $i$. Assume every voxel has positive total sensitivity

$$s_j = \sum_{i=1}^m P_{ij} > 0 \qquad (j = 1, \dots, n).$$

For a nonnegative voxel activity vector $x \in \mathbb{R}_{\ge 0}^n$, the expected detector counts are $\bar{y}_i(x) = (P x)_i = \sum_{j=1}^n P_{ij} x_j$. The **PET Poisson emission model** specifies that observed counts $Y = (Y_1, \dots, Y_m) \in \mathbb{N}^m$ are independent with $Y_i \sim \operatorname{Poisson}((P x)_i)$ (with $\operatorname{Poisson}(0)$ the point mass at $0$). For an observed count vector $y \in \mathbb{N}^m$ and any $x \in \mathbb{R}_{\ge 0}^n$ satisfying $(P x)_i > 0$ whenever $y_i > 0$, the Poisson log-likelihood (up to the constant $-\sum_{i=1}^m \ln(y_i!)$ independent of $x$) is

$$\ell(x) = \sum_{i=1}^m \bigl(y_i \ln (P x)_i - (P x)_i\bigr),$$

using the convention $0 \ln 0 = 0$.

## Depends on

None.

## Proof depends on

None.

## Sources

- L. A. Shepp and Y. Vardi, "Maximum likelihood reconstruction for emission tomography", *IEEE Transactions on Medical Imaging* 1(2) (1982), 113–122, Section II (independent Poisson emission count model and log-likelihood), <https://doi.org/10.1109/TMI.1982.4307558>.
- Y. Vardi, L. A. Shepp, and L. Kaufman, "A statistical model for positron emission tomography", *Journal of the American Statistical Association* 80(389) (1985), 8–20, Section 2, <https://doi.org/10.1080/01621459.1985.10477119>.
