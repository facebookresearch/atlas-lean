# Differential Optical Absorption Spectroscopy (DOAS) slant-column identifiability

In DOAS the measured optical depth $\ln(I_0(\lambda)/I(\lambda))$ is fit as narrow-band differential cross-sections times slant columns plus a degree-$p$ polynomial; the slant columns are identified by least squares exactly when no nonzero coefficient vector makes the evaluated cross-section combination a polynomial of degree at most $p$.

**Setting.** A spectrometer records intensities $I(\lambda_j) > 0$ and a reference spectrum $I_0(\lambda_j) > 0$ at $N$ distinct wavelengths $\lambda_1, \dots, \lambda_N$, with $N \ge p + 1$. Assume Beer–Lambert attenuation along one effective light path (no saturation, instrument resolution fine enough for the absorption bands, and cross sections that do not vary along the path). Absorber $i = 1, \dots, q$ has cross section $\sigma_i(\lambda) = \sigma_i^{0}(\lambda) + \sigma_i'(\lambda)$, split into a slowly varying part $\sigma_i^{0}$ and a narrow-band differential part $\sigma_i'$; its slant column is $S_i = \int \rho_i\,ds$ (number density integrated along the path). Rayleigh and Mie extinction and the smooth parts $\sigma_i^0 S_i$ are represented by a polynomial of degree $p \ge 0$ in $\lambda$. The [optical depth](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md) model is

$$
D_j = \ln\frac{I_0(\lambda_j)}{I(\lambda_j)} = \sum_{i=1}^{q} \sigma_i'(\lambda_j)\,S_i + \sum_{k=0}^{p} c_k\,\lambda_j^{k} + e_j, \qquad j = 1, \dots, N ,
$$

with errors $e_j$. Write $D = \Sigma' S + V c + e$, where $\Sigma' \in \mathbb{R}^{N \times q}$ has entries $\Sigma'_{ji} = \sigma_i'(\lambda_j)$ (the evaluated cross-section columns), $V \in \mathbb{R}^{N \times (p + 1)}$ has entries $V_{jk} = \lambda_j^{k}$, and $M = [\,\Sigma' \mid V\,]$.

**Theorem.** Since the $\lambda_j$ are distinct and $N \ge p + 1$, the Vandermonde block $V$ has full column rank $p + 1$.

**1. Slant-column identifiability.** The slant-column part $\hat S$ of every least-squares solution of $\min_{S, c} \|D - \Sigma' S - V c\|^2$ is the same vector if and only if

$$
a \in \mathbb{R}^q,\ \ \Sigma' a \in \operatorname{col} V \quad \Longrightarrow \quad a = 0 ,
$$

where the hypothesis allows $\Sigma' a = 0$. Equivalently, $M$ has full column rank $q + p + 1$; this requires $N \ge q + p + 1$.

**2. Failure case.** If some $a \ne 0$ has $\Sigma' a \in \operatorname{col} V$ (for example two absorbers with identical evaluated columns, or one whose differential cross section is a polynomial of degree at most $p$ on the fit window), the least-squares solutions form an affine family along which $S$ varies, so the slant columns are not identified.

**3. Estimator under full rank.** If $M$ has full column rank, the unique least-squares solution is $\hat\theta = (M^\top M)^{-1} M^\top D$ for $\theta = (S, c)$. If moreover $\mathbb{E}[e] = 0$, $\hat\theta$ is unbiased; if also $\operatorname{Cov}(e) = s^2 I_N$ with $s > 0$, then $\operatorname{Cov}(\hat\theta) = s^2 (M^\top M)^{-1}$, whose first $q$ diagonal entries are the slant-column variances.

**Proof.** A Vandermonde matrix with distinct nodes and at least $p + 1$ rows has full column rank. The least-squares solutions are $\hat\theta_0 + \ker M$ for any one solution $\hat\theta_0$. A vector $(a, b) \in \ker M$ means $\Sigma' a = -V b$; since $V$ has full column rank, $b$ is determined by $a$, so $\ker M = \{0\}$ exactly when the displayed implication holds, and the $S$-components of all solutions agree exactly then. Item 3 follows by substituting $D = M\theta + e$.

**Convention.** The vertical column follows from $S_i$ only after division by an air-mass factor computed separately; the DOAS fit itself determines slant columns.

## Depends on

- [Optical depth of an absorbing layer](../../../atmosphere-and-climate/optical-depth-and-transmission/optical-depth.md)

## Proof depends on

None.

## Sources

- U. Platt and J. Stutz, Differential Optical Absorption Spectroscopy: Principles and Applications, Springer (2008), Chapter 6, [DOI:10.1007/978-3-540-75776-4](https://doi.org/10.1007/978-3-540-75776-4)
