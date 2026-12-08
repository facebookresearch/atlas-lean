# Singular support and wavefront set of the Dirac delta on $\mathbb{R}$

On $\mathbb{R}$, the Dirac delta distribution $\delta_0 \in \mathcal{E}'(\mathbb{R})$ has singular support $\{0\}$ and full two-sided wavefront fiber $\mathrm{WF}(\delta_0) = \{(0, \xi) : \xi \neq 0\}$ containing both positive and negative covectors.

**Proof summary and exact computation.** Since $\delta_0$ vanishes on the open set $\mathbb{R} \setminus \{0\}$ (where it equals the smooth zero function) and is not represented by any locally integrable function near $0$, both $\operatorname{supp}(\delta_0)$ and $\operatorname{sing\,supp}(\delta_0)$ equal $\{0\}$. By the base-projection theorem $\pi(\mathrm{WF}(\delta_0)) = \operatorname{sing\,supp}(\delta_0)$, every point of $\mathrm{WF}(\delta_0)$ has base coordinate $x = 0$.

For any cutoff $\varphi \in C_c^\infty(\mathbb{R})$ with $\varphi(0) \neq 0$, we have $\varphi \delta_0 = \varphi(0) \delta_0$, whose Fourier transform under $\hat{v}(\xi) = \langle v_x, e^{-ix\xi} \rangle$ is the nonzero constant

$$
\widehat{\varphi \delta_0}(\xi) = \varphi(0) \qquad \text{for all } \xi \in \mathbb{R}.
$$

Because $|\varphi(0)| > 0$ does not decay as $|\xi| \to \infty$ in either cone $\{\xi > 0\}$ or $\{\xi < 0\}$, neither $(0, +1)$ nor $(0, -1)$ is microlocally regular. Hence

$$
\operatorname{sing\,supp}(\delta_0) = \{0\}, \qquad \mathrm{WF}(\delta_0) = \{(0, \xi) : \xi \in \mathbb{R} \setminus \{0\}\}.
$$

## Depends on

- [Hörmander's wavefront set](../wavefront-sets/hormander-wavefront-set.md)
- [Singular support of a distribution](../wavefront-sets/singular-support-of-a-distribution.md)

## Proof depends on

- [Hörmander's wavefront set](../wavefront-sets/hormander-wavefront-set.md)
- [Projection, conic closedness, and microlocal localization of wavefront sets](../wavefront-sets/wavefront-set-projection-and-localization.md)
- [Fourier transform on the Schwartz space](../../harmonic-analysis/fourier-transform/fourier-transform-clm.md)

## Sources

- Lars Hörmander, *The Analysis of Linear Partial Differential Operators I: Distribution Theory and Fourier Analysis*, 2nd ed., Classics in Mathematics, Springer, 2003, Section 8.1, [DOI: 10.1007/978-3-642-61497-2](https://doi.org/10.1007/978-3-642-61497-2).
