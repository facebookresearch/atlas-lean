# SIR structured-coalescent likelihood for serial samples

(Tang, Dudas, Bedford and Minin, Section 2.1). Fix a population size $N > 0$, a serially sampled
genealogy (coalescent times $c_1 < \dots < c_{n-1}$, terminal sampling time $c_n = s_m$, lineage
count $l(t)$, and, for $2 \le k \le n$, cuts $c_{k-1} = \mathrm{cut}(k, 0) < \dots < \mathrm{cut}(k,
\mathrm{segments}(k)) = c_k$ with lineage counts $\mathrm{segment\_lineages}(k, i)$ on the pieces)
and a time grid $c_1 = \mathrm{grid}(0) < \mathrm{grid}(1) < \dots < \mathrm{grid}(J) = c_n$ with
$J > 0$. Take any family of SIR trajectories $S, I$ (counts) and rates $\beta, \gamma$ with this
genealogy such that, for every `t` in $[c_1, c_n]$, $S(t) + I(t) \le N$, $I(t) > 0$, $\beta(t) \ge
0$ and $\gamma(t) \ge 0$, and $S, I, \beta, \gamma$ are constant on each cell $[\mathrm{grid}(j),
\mathrm{grid}(j+1))$, $j < J$. Write $\lambda(t) = \binom{l(t)}{2} \cdot \mathrm{pairRate}(t)$ for
the coalescent rate. Assume that for each $2 \le k \le n$ the function $q_k$ is continuous on
$[c_{k-1}, c_k]$, $\lambda \cdot q_k$ is integrable there and $q_k(t) = 1 - \int_{c_{k-1}}^{t}
\lambda(u) q_k(u)\,du$ for `t` in that interval, and that the genealogy density equals $C \cdot
\prod_{k=2}^{n} \lambda(c_{k-1}) \cdot q_k(c_k)$ for one constant $C > 0$ that does not depend on
the trajectory. Then, for every `t` in $[c_1, c_n]$, the jump intensity from $(S(t), I(t))$ to
$(S(t) - 1, I(t) + 1)$ is $\beta(t) S(t) I(t)$, the one to $(S(t), I(t) - 1)$ is $\gamma(t) I(t)$,
and $\lambda(t) = \binom{l(t)}{2} \cdot 2 \beta(t) S(t) / I(t)$; for one constant $C > 0$ that does
not depend on the trajectory, the density equals $C \cdot \prod_{k=2}^{n} \binom{l(c_{k-1})}{2}
\cdot (2 \beta(c_{k-1}) S(c_{k-1}) / I(c_{k-1})) \cdot \exp(-\sum_{i < \mathrm{segments}(k)}
\int_{\mathrm{cut}(k, i)}^{\mathrm{cut}(k, i+1)} \binom{\mathrm{segment\_lineages}(k, i)}{2} \cdot 2
\beta(u) S(u) / I(u)\,du)$; each of these integrals equals $\sum_{j < J} \lvert [\mathrm{cut}(k, i),
\mathrm{cut}(k, i+1)] \cap [\mathrm{grid}(j), \mathrm{grid}(j+1)] \rvert \cdot
\binom{\mathrm{segment\_lineages}(k, i)}{2} \cdot 2 \beta(\mathrm{grid}(j)) S(\mathrm{grid}(j)) /
I(\mathrm{grid}(j))$; and, for every constant $b > 0$ and every `t` in $[c_1, c_n]$,
$\mathrm{Ne}(t) = I(t) / (2 b N)$ is positive and the coalescent rate with `S` replaced by `N` and
`β` by `b` is exactly Kingman's rate $\binom{l(t)}{2} / \mathrm{Ne}(t)$.

The source states the density up to proportionality for a regular grid $t_0 < \dots < t_T$ with $t_0
< c_1$ and $t_T > s_m$, and the reduction to Kingman's coalescent as an approximation when $S(t)
\approx N$ and `β` is constant, with effective population size $I(t) / (2 \beta N)$ (Section 2.1,
Eq. (1), Eq. (2) and the sentence after Eq. (1)); no approximation error is stated here.

## Sources

- M. Tang, G. Dudas, T. Bedford and V. N. Minin, "Fitting stochastic epidemic models to gene genealogies using linear noise approximation", arXiv:1902.08877 (2019), Section 2.1, https://doi.org/10.48550/arXiv.1902.08877; published in The Annals of Applied Statistics 17 (2023), 1–22, https://doi.org/10.1214/21-aoas1583.
