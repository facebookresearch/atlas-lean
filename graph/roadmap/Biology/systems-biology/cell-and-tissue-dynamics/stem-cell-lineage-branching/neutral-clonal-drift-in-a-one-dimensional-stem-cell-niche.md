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

The conditioned expectation is not obtained by simply dividing the unconditional absorption time by the fixation probability. Write $p_k$ for the upper-exit probability and $w_k$ for the mean of $\tau$ multiplied by the upper-exit indicator. In the interior, the first-step equations give $Qp=0$ and $Qw=-p$. The boundary values are $p_0=0$, $p_N=1$ and $w_0=w_N=0$. Thus $p_k=k/N$ and $w_k=k(N^2-k^2)/(6\lambda N)$; dividing this weighted mean by $p_k$ gives the conditional formula above.

The stated range is interior. The proof also allows a start at the upper endpoint: fixation is certain and the absorption time is zero. At the lower endpoint fixation has probability zero, so the division used for the conditional mean does not apply.

## Sources

- C. Lopez-Garcia, A. M. Klein, B. D. Simons, and D. J. Winton, "Intestinal Stem Cell Replacement Follows a Pattern of Neutral Drift", *Science* 330(6005) (2010), 822–825, Supporting Online Material. <https://doi.org/10.1126/science.1196236>
- H. J. Snippert, L. G. van der Flier, T. Sato, et al., "Intestinal Crypt Homeostasis Results from Neutral Competition between Symmetrically Dividing Lgr5 Stem Cells", *Cell* 143(1) (2010), 134–144. <https://doi.org/10.1016/j.cell.2010.09.016>
- W. J. Ewens, *Mathematical Population Genetics: I. Theoretical Introduction*, 2nd ed., Springer (2004), Ch. 2, §2.11 (absorption and conditional fixation times of a symmetric birth–death walk). <https://doi.org/10.1007/978-0-387-21822-9>
