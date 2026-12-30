# Local slope of contact-probability scaling

Let $A$ be a real contact matrix over the genomic bins $0, \dots, n - 1$, $V$ the set of valid
bins and $P$ the [expected contact frequency](contact-probability-scaling.md). Let $T$ be the set
of separations $t$ with $0 < t < n$ for which some pair $i, j \in V$ has $j - i = t$. For a kernel
$K \colon \mathbb{R} \to \mathbb{R}$, [smoothing $P$ in log space](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/log-kernel-smooth.md) gives,
for real $s > 0$,

$$P_K(s) = \frac{\sum_{t \in T} K(\log s - \log t)\, P(t)}{\sum_{t \in T} K(\log s - \log t)},$$

with $P_K(s) = 0$ when the denominator is $0$. The *local slope* at $s > 0$ is the
[slope of $P_K$ on log–log axes](../../../../../Analysis/real-functions/integration/elementary-derivatives-and-integrals/log-log-slope.md),

$$\frac{d \log P_K}{d \log s}(s) = \frac{d}{du} \log P_K(e^u) \Big|_{u = \log s}.$$

Here $\log 0 = 0$, $\log x = \log \lvert x \rvert$ for $x < 0$, and the derivative is $0$ where it
does not exist. With these conventions the local slope is defined at every real $s$: at $s < 0$ it
is the one at $\lvert s \rvert$, and at $s = 0$ the one at $1$.

## Sources

- Open2C, N. Abdennur, S. Abraham, G. Fudenberg, I. M. Flyamer, A. A. Galitsyna, A. Goloborodko,
  M. Imakaev, B. A. Oksuz, S. V. Venev, Y. Xiao, et al., "Cooltools: enabling high-resolution Hi-C
  analysis in Python", PLoS Computational Biology 20 (2024) e1012067, Results,
  "Contacts-vs-distance & expected", <https://doi.org/10.1371/journal.pcbi.1012067> (PMC11098495).
