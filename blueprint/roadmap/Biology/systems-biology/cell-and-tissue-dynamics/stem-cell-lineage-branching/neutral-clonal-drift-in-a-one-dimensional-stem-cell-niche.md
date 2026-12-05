# Neutral clonal drift and fixation time in a 1D stem-cell niche

In a one-dimensional periodic niche (such as an intestinal crypt base) of $N \ge 2$ equipotent stem cells undergoing neutral nearest-neighbor replacement at rate $\lambda > 0$ per cell, a contiguous clone of size $k_0$ fixes with probability $k_0 / N$, reaches absorption in mean time $k_0(N - k_0)/(2\lambda)$, and fixes from a single stem cell in conditional mean time $(N^2 - 1)/(6\lambda)$.

**Setting.** Consider $N \ge 2$ stem cells arranged on the discrete ring $\mathbb{Z} / N\mathbb{Z}$. Each stem cell independently divides at rate $\lambda > 0$ and replaces its left or right nearest neighbor with equal probability $1/2$. Starting from a contiguous labelled arc of $k_0 \in \{1, \dots, N - 1\}$ stem cells, the clone remains contiguous until absorption at $0$ (extinction) or $N$ (monoclonal fixation). At every interior size $k \in \{1, \dots, N - 1\}$, the two clone–background interfaces contribute equal total expansion and contraction rates $q_{k, k+1} = q_{k, k-1} = \lambda$, so the clone size $K(t)$ is a symmetric continuous-time simple random walk on $\{0, 1, \dots, N\}$ with jump rate $\lambda$ in each direction and total exit rate $2\lambda$. Let $\tau = \inf\{t \ge 0 : K(t) \in \{0, N\}\}$ be the absorption time.

**Theorem (1D niche neutral drift to monoclonality).** For every $N \ge 2$, $\lambda > 0$, and $k_0 \in \{1, \dots, N - 1\}$:

1. **Monoclonal fixation probability:** $\mathbb{P}(K(\tau) = N \mid K(0) = k_0) = k_0 / N$, and $\mathbb{P}(\tau < \infty) = 1$.
2. **Unconditional mean absorption time:**

$$\mathbb{E}[\tau \mid K(0) = k_0] = \frac{k_0(N - k_0)}{2\lambda}.$$

3. **Conditional mean fixation time:**

$$\mathbb{E}[\tau \mid K(\tau) = N,\ K(0) = k_0] = \frac{N^2 - k_0^2}{6\lambda},$$

which for a single labelled stem cell ($k_0 = 1$) gives $\mathbb{E}[\tau \mid K(\tau) = N,\ K(0) = 1] = (N^2 - 1) / (6\lambda)$.

## Depends on

- [Finite birth–death chain generator](../../../../Probability/markov-chains/finite-birth-death-chains-and-moment-closure/birth-death-generator.md)

## Proof depends on

- [Finite birth–death chain generator](../../../../Probability/markov-chains/finite-birth-death-chains-and-moment-closure/birth-death-generator.md)

## Sources

- C. Lopez-Garcia, A. M. Klein, B. D. Simons, and D. J. Winton, "Intestinal Stem Cell Replacement Follows a Pattern of Neutral Drift", *Science* 330(6005) (2010), 822–825, Supporting Online Material. <https://doi.org/10.1126/science.1196236>
- H. J. Snippert, L. G. van der Flier, T. Sato, et al., "Intestinal Crypt Homeostasis Results from Neutral Competition between Symmetrically Dividing Lgr5 Stem Cells", *Cell* 143(1) (2010), 134–144. <https://doi.org/10.1016/j.cell.2010.09.016>
- W. J. Ewens, *Mathematical Population Genetics: I. Theoretical Introduction*, 2nd ed., Springer (2004), Ch. 2, §2.11 (absorption and conditional fixation times of a symmetric birth–death walk). <https://doi.org/10.1007/978-0-387-21822-9>
