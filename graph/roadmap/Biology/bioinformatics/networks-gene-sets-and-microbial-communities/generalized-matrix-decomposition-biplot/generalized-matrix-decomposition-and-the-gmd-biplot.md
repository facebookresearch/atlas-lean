# Generalized matrix decomposition and the GMD biplot

**Setting.** Let $X \in \mathbb R^{n \times p}$ be a column-centered data matrix of rank $K$ (for microbiome data: $n$ samples by $p$ taxa, e.g. after a centered log-ratio transform). Let $H \in \mathbb R^{n\times n}$ and $R \in \mathbb R^{p \times p}$ be positive semidefinite similarity kernels on samples and on variables. A typical sample kernel comes from a matrix $D$ of squared dissimilarities, such as squared UniFrac distances, via $H = -\tfrac12 J D J$ with $J = I_n - \tfrac1n \mathbf 1_n \mathbf 1_n^{\mathsf T}$; when $D$ holds squared Euclidean distances between rows, $H = XX^{\mathsf T}$. Define

$$\|X\|_{H,R}^2 = \operatorname{tr}(X R X^{\mathsf T} H).$$

**Generalized matrix decomposition (GMD).** For $q \le K$, the GMD solution is

$$(\tilde U, \tilde V, \tilde S) = \arg\min_{U,S,V} \|X - U S V^{\mathsf T}\|_{H,R}^2 \quad \text{s.t. } U^{\mathsf T} H U = I_q,\ V^{\mathsf T} R V = I_q,\ \operatorname{diag}(S) \ge 0,$$

with $S$ diagonal. For $H = I_n$, $R = I_p$ it is the truncated singular value decomposition.

**Proposition.** If $H$ and $R$ are positive definite, that is positive semidefinite of full rank, let $U_0 D_0 V_0^{\mathsf T}$ be the first $q$ singular triplets of $H^{1/2} X R^{1/2}$. Then $\tilde U = H^{-1/2} U_0$, $\tilde V = R^{-1/2} V_0$ and $\tilde S = D_0$ form a GMD solution. If moreover the nonzero singular values of $H^{1/2} X R^{1/2}$ are distinct, every GMD solution is this one up to the order of its $q$ components and a common sign change of matching columns of $\tilde U$ and $\tilde V$.

**GMD biplot.** Take $R = I_p$ and let $v_1, v_2$ be the first two columns of $\tilde V$. Plot sample $i$ at $(x_i^{\mathsf T} v_1, x_i^{\mathsf T} v_2)$ and variable $j$ as the arrow $(e_j^{\mathsf T} v_1, e_j^{\mathsf T} v_2)$; a new sample $x^*$ is projected to $(x^{*\mathsf T} v_1, x^{*\mathsf T} v_2)$. The display explains the fraction $(\tilde\sigma_1^2 + \tilde\sigma_2^2)/\operatorname{tr}(XX^{\mathsf T}H)$ of $\|X\|_{H,I}^2$, where $\tilde\sigma_k$ are the GMD values in nonincreasing order. In the covariance form ($U^{\mathsf T}HU = I_q$, $V^{\mathsf T}V = I_q$), $\|X\|_{H,I}^2 = \sum_{m} s_m^2 = \sum_{j=1}^p \sum_m v_{jm}^2 s_m^2$, so $\sum_m v_{jm}^2 s_m^2 / \|X\|_{H,I}^2$ is the share of $H$-weighted variability attributable to variable $j$.

## Expansion

For positive definite $H$ and $R$, the solution of the Proposition satisfies

$$\text{(a)}\ \ X R X^{\mathsf T} H \tilde U = \tilde U \tilde S^2, \qquad \text{(b)}\ \ \tilde V \tilde S = X^{\mathsf T} H \tilde U,$$

since $H^{1/2} X R X^{\mathsf T} H^{1/2} U_0 = U_0 D_0^2$ and $R^{1/2} X^{\mathsf T} H^{1/2} U_0 = V_0 D_0$: the squared GMD values are eigenvalues of $XRX^{\mathsf T}H$ with eigenvectors the columns of $\tilde U$, and the right vectors follow from the left ones by duality.

The SVD biplot implicitly uses the Euclidean kernel $XX^{\mathsf T} = -\tfrac12 J\Delta^E J$. Principal-coordinate plots built from a non-Euclidean kernel $H$ position samples but give no variable directions; an approximate-duality fix that keeps the PCoA sample vectors and fits $V$ by least squares can produce out-of-order "singular values", so the full decomposition is needed before choosing which axes to plot. The GMD instead optimizes a single criterion that weights the reconstruction error by $H$ (and optionally $R$, e.g. a phylogenetic kernel on taxa), keeps the values ordered, and so needs only $q = 2$ components. Since $X^{\mathsf T}HX$ and $XX^{\mathsf T}H$ share their nonzero spectrum, the GMD axes emphasize directions where the data covariance and the sample kernel are jointly large: a direction with small raw variance but large kernel eigenvalue can dominate, which is why the GMD biplot can separate sample groups that an approximate-duality biplot mixes.

## Sources

- Y. Wang, T. W. Randolph, A. Shojaie, J. Ma, "The generalized matrix decomposition biplot and its application to microbiome data", mSystems 4:e00504-19 (2019), Materials and Methods (Equation 3 and Proposition 1) and Discussion, <https://doi.org/10.1128/mSystems.00504-19>, PMCID PMC6918030.
- G. I. Allen, L. Grosenick, J. Taylor, "A generalized least-square matrix decomposition", *Journal of the American Statistical Association* 109(505) (2014), 145–159, <https://doi.org/10.1080/01621459.2013.852978>: Section 2.2, problem (4) (p. 147); Section 2.3, Theorem 1 (pp. 147–148), the GMD solution from an SVD of $\tilde Q^{\mathsf T} X \tilde R$ with $Q = \tilde Q\tilde Q^{\mathsf T}$ and $R = \tilde R\tilde R^{\mathsf T}$, and $\tilde Q = Q^{1/2}$ when $Q$ is full rank; Corollary 4 (p. 148), the GMD factors of the nonzero GMD values "essentially unique (up to a sign change)" for full-rank $Q$ and $R$ and distinct nonzero GMD values, which by Theorem 1 are the nonzero singular values of $\tilde Q^{\mathsf T} X \tilde R$; and the remark after Theorem 1 (p. 148) that rank-deficient $Q$ and $R$ allow possibly many optimal points. The relations (a) and (b) in the Expansion are derived there from Theorem 1.
