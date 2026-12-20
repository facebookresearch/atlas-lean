# Block-matrix linearization of the random-features ridge resolvent

The three trace functionals $\Psi_1, \Psi_2, \Psi_3$ decomposing the random-features ridge risk are obtained as first-order and mixed second-order partial derivatives of the log-determinant of a five-parameter symmetric $(N + n) \times (N + n)$ block matrix.

Set $M = N + n$, $Q = \frac{1}{d} \Theta \Theta^\top \in \mathbb{R}^{N \times N}$, $H = \frac{1}{d} X X^\top \in \mathbb{R}^{n \times n}$, $Z = \frac{1}{\sqrt{d}} \sigma(X \Theta^\top / \sqrt{d}) \in \mathbb{R}^{n \times N}$, $Z_1 = \frac{\mu_1}{d} X \Theta^\top \in \mathbb{R}^{n \times N}$, and $\Xi = (Z^\top Z + \lambda \psi_{1, d} \psi_{2, d} I_N)^{-1}$ (Equations (54) and (57)), where $\psi_{1, d} = N/d$ and $\psi_{2, d} = n/d$. Define the three risk-decomposition trace functionals (Proposition 8.1, Equation (59)):

$$
\Psi_1 = \frac{1}{d} \operatorname{Tr}[Z_1^\top Z \Xi], \qquad \Psi_2 = \frac{1}{d} \operatorname{Tr}[\Xi(\mu_1^2 Q + \mu_*^2 I_N)\Xi Z^\top H Z], \qquad \Psi_3 = \frac{1}{d} \operatorname{Tr}[\Xi(\mu_1^2 Q + \mu_*^2 I_N)\Xi Z^\top Z].
$$

For $q = (s_1, s_2, t_1, t_2, p) \in \mathbb{R}^5$ and $\xi \in \mathbb{C}_+$, define the symmetric $M \times M$ block matrix and log-determinant (Equations (60)–(61))

$$
A(q) = \begin{pmatrix} s_1 I_N + s_2 Q & Z^\top + p Z_1^\top \\[4pt] Z + p Z_1 & t_1 I_n + t_2 H \end{pmatrix}, \qquad G_d(\xi; q) = \frac{1}{d} \sum_{i=1}^M \operatorname{Log}\bigl(\lambda_i(A(q)) - \xi\bigr).
$$

Then by Proposition 8.2 (Equations (62)–(63)), $\frac{d}{d\xi} G_d(\xi; q) = -\frac{1}{d} \operatorname{Tr}[(A(q) - \xi I_M)^{-1}]$, and at $\xi_* = i (\psi_1 \psi_2 \lambda)^{1/2}$ and $q = 0$,

$$
\Psi_1 = \frac{1}{2} \partial_p G_d(\xi_*; 0), \qquad \Psi_2 = -\mu_*^2 \partial_{s_1, t_2} G_d(\xi_*; 0) - \mu_1^2 \partial_{s_2, t_2} G_d(\xi_*; 0), \qquad \Psi_3 = -\mu_*^2 \partial_{s_1, t_1} G_d(\xi_*; 0) - \mu_1^2 \partial_{s_2, t_1} G_d(\xi_*; 0).
$$

## Depends on

- [Random-features ridge regression model in the proportional regime](random-features-ridge-model.md)
- [Coupled Stieltjes fixed-point equations for random-features ridge regression](stieltjes-self-consistent-equations-rf.md)

## Proof depends on

- [Ridge estimate](../../least-squares-ridge-and-lasso-regression/ridge-estimate.md)
- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 8, Equations (54), (57)–(63), Proposition 8.1, and Proposition 8.2. <https://doi.org/10.1002/cpa.22008>
