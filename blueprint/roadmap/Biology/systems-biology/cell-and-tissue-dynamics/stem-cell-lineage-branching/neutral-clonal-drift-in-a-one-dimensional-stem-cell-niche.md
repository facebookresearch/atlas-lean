# Neutral clonal drift and fixation time in a 1D stem-cell niche

For the clone-size walk below, the fixation probability is $k_0/N$, the mean absorption time is $k_0(N-k_0)/(2\lambda)$, and the conditional mean fixation time from one cell is $(N^2-1)/(6\lambda)$.

**Setting.** Let $N\ge2$, $\lambda>0$ and $0<k_0<N$. Let $K$ start at $k_0$ on $\{0,\ldots,N\}$, jump from each interior size to each neighbour at rate $\lambda$, and be absorbed at $0$ or $N$. Let $\tau$ be its first hitting time of $\{0,N\}$.

**Theorem (1D niche neutral drift to monoclonality).** For every $N \ge 2$, $\lambda > 0$, and $k_0 \in \{1, \dots, N - 1\}$:

1. **Monoclonal fixation probability:** $\mathbb{P}(K(\tau) = N \mid K(0) = k_0) = k_0 / N$, and $\mathbb{P}(\tau < \infty) = 1$.
2. **Unconditional mean absorption time:**

$$\mathbb{E}[\tau \mid K(0) = k_0] = \frac{k_0(N - k_0)}{2\lambda}.$$

3. **Conditional mean fixation time:**

$$\mathbb{E}[\tau \mid K(\tau) = N,\ K(0) = k_0] = \frac{N^2 - k_0^2}{6\lambda},$$

which for a single labelled stem cell ($k_0 = 1$) gives $\mathbb{E}[\tau \mid K(\tau) = N,\ K(0) = 1] = (N^2 - 1) / (6\lambda)$.

## Sources

- C. Lopez-Garcia, A. M. Klein, B. D. Simons, and D. J. Winton, "Intestinal Stem Cell Replacement Follows a Pattern of Neutral Drift", *Science* 330(6005) (2010), 822–825, Supporting Online Material. <https://doi.org/10.1126/science.1196236>
- H. J. Snippert, L. G. van der Flier, T. Sato, et al., "Intestinal Crypt Homeostasis Results from Neutral Competition between Symmetrically Dividing Lgr5 Stem Cells", *Cell* 143(1) (2010), 134–144. <https://doi.org/10.1016/j.cell.2010.09.016>
- W. J. Ewens, *Mathematical Population Genetics: I. Theoretical Introduction*, 2nd ed., Springer (2004), Ch. 2, §2.11 (absorption and conditional fixation times of a symmetric birth–death walk). <https://doi.org/10.1007/978-0-387-21822-9>
