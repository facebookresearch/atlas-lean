# Two-type Galton–Watson model of antibiotic killing

A discrete-time two-type branching process tracks live and dead bacterial cells exposed to a fixed antibiotic concentration, together with a Hill-type offspring mean whose threshold defines the minimal inhibitory concentration.

**Two-type branching process.** Fix an antibiotic concentration $c \ge 0$ and nonnegative probabilities $p_0, p_1, p_2 \ge 0$ with $p_0 + p_1 + p_2 = 1$ (which may depend on $c$). Let $\{(\xi_i^{(k)}, \eta_i^{(k)}) : k \ge 0,\ i \ge 1\}$ be independent identically distributed $\mathbb{N}^2$-valued random vectors with distribution

$$
\mathbb{P}\big((\xi, \eta) = (0, 1)\big) = p_0, \qquad \mathbb{P}\big((\xi, \eta) = (1, 0)\big) = p_1, \qquad \mathbb{P}\big((\xi, \eta) = (2, 0)\big) = p_2,
$$

representing death (producing one dead cell), survival without division, and binary division, respectively. Starting from $(X_0, Y_0) = (x_0, 0)$ with an integer initial live population $x_0 \ge 1$, the **two-type Galton–Watson process of live and dead cells** $\mathbf{X}_n = (X_n, Y_n)$ evolves for $n \ge 0$ by

$$
X_{n+1} = \sum_{i=1}^{X_n} \xi_i^{(n)}, \qquad Y_{n+1} = Y_n + \sum_{i=1}^{X_n} \eta_i^{(n)}.
$$

When the initial live population $x_0$ is emphasized, write $\mathbf{X}_{n, x_0} = (X_{n, x_0}, Y_{n, x_0})$ and define the **total cell count** (live and dead genomes combined, as measured by quantitative PCR) by $Z_{n, x_0} = X_{n, x_0} + Y_{n, x_0}$ (abbreviated $Z_n = X_n + Y_n$).

The live-offspring generating function is $f(s) = p_0 + p_1 s + p_2 s^2$ for $s \in [0, 1]$, the **offspring mean** is $m = \mathbb{E}\xi = p_1 + 2 p_2 \in [0, 2]$, and the two-type **offspring mean matrix** is

$$
\mathbf{M} = \begin{pmatrix} m & p_0 \\ 0 & 1 \end{pmatrix}.
$$

**Concentration–response curve and MIC.** For positive parameters $\alpha > 0$ and $\beta > 0$, the **Hill-type offspring mean** as a function of concentration $c \ge 0$ is

$$
m(c) = m_{\alpha, \beta}(c) = \frac{2}{1 + \alpha c^\beta},
$$

with $0^\beta = 0$, so that $m(0) = 2$ and $m(c) \in (0, 2)$ is strictly decreasing on $(0, \infty)$. The **minimal inhibitory concentration** (MIC) is the smallest concentration preventing supercritical growth:

$$
\vartheta = \mathrm{MIC} = \min\{c \ge 0 : m(c) \le 1\} = \alpha^{-1/\beta}.
$$

## Depends on

None.

## Proof depends on

None.

## Related topics

- [Mean total cell count in the antibiotic-killing branching model](mean-total-cell-count-in-antibiotic-killing.md) gives the exact expectation and sharp bounds for $Z_{n, 1}$.
- [Quantitative-PCR estimation procedure for the minimal inhibitory concentration](qpcr-mic-estimation-procedure.md) defines the statistical estimators from cycle-threshold data.

## Sources

- Anita Bogdanov, Péter Kevei, Máté Szalai and Dezső Virok, "Stochastic Modeling of In Vitro Bactericidal Potency", *Bulletin of Mathematical Biology* 84(1) (2022), 6, <https://doi.org/10.1007/s11538-021-00967-4>; section and equation locators verified in the authors' manuscript arXiv:2104.11525v1 (2021), Section 1 (Eq. (1)), Section 2, and Section 4, <https://doi.org/10.48550/arXiv.2104.11525>.
