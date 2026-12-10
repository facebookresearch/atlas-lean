# M-step from uni-reads only

Let $S_1, \dots, S_N$ be alignable sets of bin pairs with
$S_i = \{z_i\}$ for every read $i$ (every read a uni-read), let $\pi$ be contact probabilities with
$\pi_{z_i} > 0$ for every $i$, and let $\mathrm{Spline}$ be spline estimates. Then the M-step is

$$\pi'_{(j,k)} = \frac{\sum_{i=1}^N Z_{i,(j,k)} + N \cdot \mathrm{Spline}(j, k)}
{N + \sum_{j'\lt k'} N \cdot \mathrm{Spline}(j', k')}, \qquad Z_{i,(j,k)} = \mathbf 1[z_i = (j, k)].$$

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", M-step display.
