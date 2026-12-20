# Coupled Stieltjes fixed-point equations for random-features ridge regression

The proportional-limit prediction risk of random-features ridge regression is determined by a pair of analytic Stieltjes functions $(\nu_1, \nu_2)$ solving coupled algebraic fixed-point equations parameterized by $(\psi_1, \psi_2, \zeta, \bar{\lambda})$.

Let $\psi_1, \psi_2 \in (0, \infty)$, $\zeta \in (0, \infty)$, and $\bar{\lambda} = \lambda / \mu_*^2 > 0$. For $\xi \in \mathbb{C}_+$ (evaluated along the imaginary axis at $\xi = i \sqrt{\psi_1 \psi_2 \bar{\lambda}}$), the **Mei–Montanari self-consistent fixed-point equations** (Section 5, Definition 1, Equations (15)–(20)) are

$$
\nu_1 = \psi_1 \left(-\xi - \nu_2 - \frac{\zeta^2 \nu_2}{1 - \zeta^2 \nu_1 \nu_2}\right)^{-1}, \qquad \nu_2 = \psi_2 \left(-\xi - \nu_1 - \frac{\zeta^2 \nu_1}{1 - \zeta^2 \nu_1 \nu_2}\right)^{-1}.
$$

For $\operatorname{Im}(\xi) > C$ sufficiently large, there is a unique analytic solution $(\nu_1(\xi), \nu_2(\xi))$ satisfying $|\nu_i(\xi)| \le \psi_i / \operatorname{Im}(\xi)$ ($i = 1, 2$), which extends uniquely to $\mathbb{C}_+$ with $\operatorname{Im}(\nu_i(\xi)) > 0$. Defining $\chi = \nu_1(i\sqrt{\psi_1 \psi_2 \bar{\lambda}}) \, \nu_2(i\sqrt{\psi_1 \psi_2 \bar{\lambda}})$ determines the explicit deterministic bias and variance functions $\mathscr{B}(\zeta, \psi_1, \psi_2, \bar{\lambda})$ and $\mathscr{V}(\zeta, \psi_1, \psi_2, \bar{\lambda})$ of Definition 1.

## Depends on

- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Gaussian Hermite activation parameters for random features](hermite-activation-decomposition-parameters.md)

## Proof depends on

- [Stieltjes transform of a probability measure](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/stieltjes-transform-and-inversion.md)
- [Marchenko–Pastur distribution and its Stieltjes transform](../../../../../Probability/high-dimensional-probability/random-matrices/wigner-s-semicircle-law/spectral-laws-and-dyson-bm/marchenko-pastur-distribution.md)

## Sources

- S. Mei and A. Montanari, *The generalization error of random features regression: precise asymptotics and the double descent curve*, Communications on Pure and Applied Mathematics 75(4) (2022), 667–766, Section 5, Definition 1, Equations (15)–(20). <https://doi.org/10.1002/cpa.22008>
