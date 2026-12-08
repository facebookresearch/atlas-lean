# M-step for Hi-C contact probabilities

For alignable sets $S_1, \dots, S_N$ of bin pairs,
spline estimates $\mathrm{Spline}$ and contact probabilities $\pi$, the M-step is

$$\pi'_{(j,k)} = \frac{\sum_{i=1}^N Z_{i,(j,k)} + N \cdot \mathrm{Spline}(j, k)}
{N + \sum_{j'\lt k'} N \cdot \mathrm{Spline}(j', k')},$$

with the E-step weights
$Z_{i,(j,k)} = \pi_{(j,k)} \mathbf 1[(j, k) \in S_i] / \sum_{(j',k') \in S_i} \pi_{(j',k')}$.
In Lean each quotient is $0$ when its denominator is $0$.

## Sources

- Y. Zheng, F. Ay, S. Keleş, "Generative modeling of multi-mapping reads with mHi-C advances analysis of Hi-C studies", eLife 8 (2019) e38070, Materials and methods, "mHi-C generative model and parameter estimation", E-step and M-step displays.
