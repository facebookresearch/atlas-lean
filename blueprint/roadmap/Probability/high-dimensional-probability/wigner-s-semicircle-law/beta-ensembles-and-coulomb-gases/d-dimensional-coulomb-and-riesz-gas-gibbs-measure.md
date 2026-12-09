# Canonical Gibbs measure for d-dimensional Coulomb and Riesz gases

A $d$-dimensional Coulomb or Riesz gas at inverse temperature $\beta > 0$ is the $N$-particle Gibbs measure on $(\mathbb{R}^d)^N$ with pairwise repulsive interaction $g(x) = -\log|x|$ ($d \in \{1, 2\}$), $g(x) = |x|^{2-d}$ ($d \ge 3$), or $g(x) = |x|^{-s}$ ($\max(0, d - 2) < s < d$) confined by an external potential $N V(x)$.

Fix a spatial dimension $d \ge 1$, an inverse temperature $\beta > 0$, and an interaction kernel $g : \mathbb{R}^d \setminus \{0\} \to \mathbb{R}$ belonging to one of three regimes:

1. **Logarithmic ($d = 1$ or $d = 2$, $s = 0$):** $g(x) := -\log |x|$ (with $d = 2$ being the two-dimensional Coulomb interaction satisfying $-\Delta g = 2\pi \delta_0$).
2. **Higher-dimensional Coulomb ($d \ge 3$, $s = d - 2$):** $g(x) := |x|^{2 - d}$ (satisfying $-\Delta g = c_d \delta_0$ with $c_d = (d - 2) |S^{d-1}|$).
3. **General Riesz ($d \ge 1$, $\max(0, d - 2) < s < d$):** $g(x) := |x|^{-s}$.

Let $V : \mathbb{R}^d \to (-\infty, \infty]$ be a lower semicontinuous confining potential finite on a set of positive Lebesgue measure, satisfying the Leblé–Serfaty integrability condition for some $0 < \beta_1 \le \beta$:

$$
\int_{\mathbb{R}^d} \exp\!\left(-\frac{\beta_1}{2}\bigl(V(x) - 2\log(1 + |x|)\bigr)\right) dx < \infty \quad (s = 0), \qquad \int_{\mathbb{R}^d} \exp\!\left(-\frac{\beta_1}{2} V(x)\right) dx < \infty \quad (s > 0),
$$

together with $\lim_{|x| \to \infty} (V(x) - 2\log|x|) = +\infty$ for $s = 0$ (or $\lim_{|x| \to \infty} V(x) = +\infty$ for $s > 0$). The **$N$-particle Hamiltonian** on $\vec{X}_N = (x_1, \dots, x_N) \in (\mathbb{R}^d)^N$ is

$$
\mathcal{H}_N(\vec{X}_N) := \sum_{1 \le i \ne j \le N} g(x_i - x_j) + N \sum_{i=1}^N V(x_i),
$$

and the **canonical Gibbs measure** $\mathbb{P}_{N,\beta}$ on $(\mathbb{R}^d)^N$ is

$$
d\mathbb{P}_{N,\beta}(\vec{X}_N) := \frac{1}{Z_{N,\beta}} \exp\!\left(-\frac{\beta}{2} N^{-s/d}\, \mathcal{H}_N(\vec{X}_N)\right) dx_1 \cdots dx_N,
$$

where the integrability condition guarantees $Z_{N,\beta} \in (0, \infty)$ for all $N \ge 1$, and the temperature scaling $N^{-s/d}$ matches the microscopic inter-particle spacing $N^{-1/d}$ (reducing to $1$ in the logarithmic cases $s = 0$).

## Depends on

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Weighted logarithmic energy and equilibrium measure](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Proof depends on

- [Logarithmic potential of a planar probability measure](../spectral-laws-and-dyson-bm/logarithmic-potential-and-girko-hermitization.md)
- [Weighted logarithmic energy and equilibrium measure](weighted-logarithmic-energy-and-equilibrium-measure.md)
- [General one-dimensional beta-ensemble with confining potential](general-one-dimensional-beta-ensemble.md)

## Sources

- T. Leblé and S. Serfaty, *Large deviation principle for empirical fields of log and Riesz gases*, Invent. Math. 210 (2017), no. 3, 645–757, [DOI](https://doi.org/10.1007/s00222-017-0738-0), Section 1.1, equations (1.1)–(1.2) and Section 2.1.
- S. Serfaty, *Coulomb Gases and Ginzburg–Landau Vortices*, Zurich Lectures in Advanced Mathematics, European Mathematical Society (2015), [EMS](https://doi.org/10.4171/152), Chapter 1, Section 1.1.
