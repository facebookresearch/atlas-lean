# Jacobian, acceleration and curvature of a Gaussian-kernel vector field

**Setting.** Let $f:\mathbb R^k \to \mathbb R^k$ be a vector field written as a finite combination of Gaussian kernels centred at control points $\tilde x_1, \dots, \tilde x_m \in \mathbb R^k$,

$$f(x) = \sum_{j=1}^{m} \Gamma(x, \tilde x_j)\, c_j, \qquad \Gamma(x, \tilde x) = \exp\bigl(-w\,\lVert x - \tilde x\rVert^2\bigr),$$

with bandwidth parameter $w > 0$ and coefficient vectors $c_j \in \mathbb R^k$.

**Jacobian.** Since $\partial_x \Gamma(x, \tilde x) = -2w\,\Gamma(x, \tilde x)\,(x - \tilde x)^{\top}$,

$$J(x) = \frac{\partial f}{\partial x} = -2w \sum_{j=1}^{m} \Gamma(x, \tilde x_j)\, c_j\, (x - \tilde x_j)^{\top} = -2w\, C^{\top} K D,$$

where $C = [c_1, \dots, c_m]^{\top}$, $K = \operatorname{diag}\bigl(\Gamma(x, \tilde x_1), \dots, \Gamma(x, \tilde x_m)\bigr)$ and $D = [x - \tilde x_1, \dots, x - \tilde x_m]^{\top}$.

**Derived quantities at a point $x$** with velocity $v = f(x)$:

- divergence $\nabla \cdot f = \operatorname{tr} J$;
- along any curve $x(t)$ through $x$ whose velocity there is $f(x)$, $\frac{d}{dt} f(x(t)) = Jv$; on the streamline this is the acceleration $a$;
- for $v \ne 0$, along such a curve $\frac{d}{dt}\frac{f(x(t))}{\lVert f(x(t))\rVert} = \lVert v\rVert\,\kappa$ with $\kappa = \frac{Jv\,(v\cdot v) - v\,(v\cdot Jv)}{\lVert v\rVert^4}$; on the streamline, $\kappa = \frac{1}{\lVert v\rVert}\frac{d}{dt}\frac{v}{\lVert v\rVert}$ is its curvature vector;

- in dimension $3$, the curl $\nabla \times f$ from the antisymmetric part of $J$.

**Back to gene space.** If $f$ is learned in coordinates $z = Q^{\top} x$ given by $k$ orthonormal principal axes $Q \in \mathbb R^{d \times k}$ of a $d$-gene space, the gene-space field $x \mapsto Q f(Q^{\top} x)$ has Jacobian $G = Q J Q^{\top}$.

## Remarks

The source's claims beyond the statement above. Qiu et al. (2022), STAR Methods, "Vector Field Reconstruction in the Reproducing Kernel Hilbert Space": "For a function in the RKHS space, i.e., f ∈ H, The function can be evaluated at any point in X, as a summation of Gaussian kernels centered on the so-called “control points”". The same STAR Methods, "Differential geometry analysis of the reconstructed single-cell vector field": "Although acceleration and curvature are mathematically defined on streamlines, the actual calculation, as shown above, can be done pointwise using only the velocity and the Jacobian evaluated at the point of interest. Because the acceleration or the curvature can be calculated for any point in the state space, one obtains the acceleration or curvature vector field." The same section: "The obtained Jacobian G here is only an approximation of the true gene-specific Jacobian, as only k < d principal components are used."

## Sources

- X. Qiu, Y. Zhang, J. D. Martin-Rufino, C. Weng, S. Hosseinzadeh, D. Yang, A. N. Pogson, M. Y. Hein, K. H. J. Min, L. Wang, et al., *Mapping transcriptomic vector fields of single cells*, Cell 185 (2022), <https://doi.org/10.1016/j.cell.2021.12.045>, PMCID PMC9332140. STAR Methods, "Differential geometry analysis of the reconstructed single-cell vector field" (analytic Jacobian $J = -2wC^{\top}KD$, divergence, curl, acceleration $a = Jv$, curvature, $G = QJQ^{\top}$) and "Vector Field Reconstruction in the Reproducing Kernel Hilbert Space".
