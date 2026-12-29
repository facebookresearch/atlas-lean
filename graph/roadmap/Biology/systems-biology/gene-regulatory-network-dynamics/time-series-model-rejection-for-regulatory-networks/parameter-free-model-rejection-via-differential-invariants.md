# Parameter-free rejection of ODE models via differential invariants and an augmented singular value test

**Setting.** A polynomial or rational ODE model with inputs $\mathbf{u}$, measured outputs $\mathbf{y}$, hidden states and unknown parameters $\mathbf{p}$ is reduced by differential elimination (Ritt pseudodivision, Rosenfeld–Gröbner or differential Gröbner bases) to input–output relations, *differential invariants*, of the form

$$\sum_{i=1}^n c_i(\mathbf{p})\,\psi_i(\mathbf{u}, \mathbf{y}) = \xi(\mathbf{u}, \mathbf{y}),$$

where the $\psi_i$ and $\xi$ are differential monomials/polynomials in $\mathbf{u}, \dot{\mathbf{u}}, \dots, \mathbf{y}, \dot{\mathbf{y}}, \dots$ and the $c_i$ are rational in $\mathbf{p}$, normalised so one coefficient is $1$. Evaluating at times $t_1, \dots, t_m$ ($m > n$) gives a linear system $A\kappa = b$ with $A_{ji} = \psi_i(\mathbf{u}(t_j), \mathbf{y}(t_j))$, $b_j = \xi(\mathbf{u}(t_j), \mathbf{y}(t_j))$ and unknown $\kappa = (c_i(\mathbf{p}))_i$; several invariants give a block-diagonal system. If the model generated the data, the system is solvable for some $\kappa$, whatever the parameter values.

**Theorem (augmented-matrix test).** Let $\tilde A, \tilde b$ be the matrices computed from noisy data (derivatives estimated, e.g., by Gaussian process regression). Under the null hypothesis $b \in \mathrm{range}(A)$,

$$\sigma_{n+1}\big([\tilde A, \tilde b]\big) \le \big\|[\tilde A - A,\ \tilde b - b]\big\| \le \|\tilde A - A\| + \|\tilde b - b\|,$$

where $\sigma_{n+1}$ is the $(n+1)$-st singular value. If the left side exceeds the right side, the model is rejected without estimating any parameter.

**Theorem (Gaussian tail bound).** If $C \in \mathbb{R}^{m \times n}$ is fixed and $Z$ has i.i.d. $N(0,1)$ entries, then for all $x \ge 0$

$$\Pr\big(\|C \circ Z\| \ge x\big) \le (m+n)\exp\Big(-\frac{x^2}{2\sigma^2}\Big), \qquad \sigma^2 = \max\Big(\max_i\|C_{i,:}\|^2,\ \max_j\|C_{:,j}\|^2\Big).$$

In the noise model used by the test, $\tilde A-A=\epsilon C_A\circ Z_A$ and $\tilde b-b=\epsilon C_b\circ Z_b$, where $Z_A$ and $Z_b$ have the shapes of $A$ and $b$ and each array has independent standard normal entries. For fixed scales $C_A,C_b$, the Gaussian tail bound above applies to $\epsilon C_A$ and to $\epsilon C_b$.

## Proof sketch

Solvability means $\mathrm{rank}[A, b] = \mathrm{rank}\,A \le n$, so $\sigma_{n+1}([A, b]) = 0$, and Weyl's inequality $|\sigma_k(X) - \sigma_k(Y)| \le \|X - Y\|$ transfers this to the observed matrix up to the perturbation size. The Hadamard-product bound is a matrix Bernstein-type inequality for Gaussian series. The test can only reject: it may fail to reject when $A$ is numerically rank-deficient, and is uninformative when $m \le n$. Applied to time courses, it discriminates between competing mechanisms (e.g., alternative kinetic or signalling schemes) using only the structure of their invariants.

## Remarks

The source's claims beyond the statement above. To choose the scales, the source considers multiplicative noise on the data: if $A_{ij}=\phi_{ij}(x)$, a first-order expansion of $\phi_{ij}$ motivates the plug-in scale $(C_A)_{ij}=\|\nabla\phi_{ij}(\tilde x)\circ\tilde x\|$, with the analogous choice for $b$ (arXiv:1603.09730v1, Section 4.1).

## Expansion

No single declaration states both theorems, so the page links none. Their parts are stated, unlinked, in the namespace `Domains.Biology.Dynamics.ModelRejectionDifferentialInvariants` and in `ProbabilityTheory`:

- the setting: `dataMatrix` and `dataVector` build $A$ and $b$ from the $\psi_i$, $\xi$ and the sampling times, and `solvable_of_invariant` shows that $A\kappa = b$ has the solution $\kappa = c$ when the coefficients $c$ satisfy the differential invariant along the trajectory;
- the augmented-matrix test: `augmented_test`, with `augment` forming $[A, b]$, does not require $m > n$; singular values are indexed from $0$, so `singularValues n` is $\sigma_{n+1}$ in the page's setting;
- the noise model: `IsStdGaussianMatrix`, `IsHadamardNoise` and `IsHadamardNoiseVec`;
- the Gaussian tail bound: `ProbabilityTheory.measureReal_norm_hadamard_gaussian_ge` uses the coordinates of the product Gaussian measure as the entries of $Z$ and assumes $m+n \ge 1$. When $\sigma^2=0$, Lean's convention for division by zero makes the right-hand side $m+n$, whereas the displayed fraction is ordinarily undefined.

## Sources

- Heather A. Harrington, Kenneth L. Ho and Nicolette Meshkat, "A Parameter-Free Model Comparison Test Using Differential Algebra", *Complexity* 2019 (2019), 6041981, <https://doi.org/10.1155/2019/6041981>. Preprint version: arXiv:1603.09730v1 (2016), Section 2.4 (model rejection using differential invariants), Section 3.2 (augmented matrix theorem), Section 4.1 (noise model) and Theorem 4.1 (Hadamard tail bound), <https://doi.org/10.48550/arXiv.1603.09730>.
