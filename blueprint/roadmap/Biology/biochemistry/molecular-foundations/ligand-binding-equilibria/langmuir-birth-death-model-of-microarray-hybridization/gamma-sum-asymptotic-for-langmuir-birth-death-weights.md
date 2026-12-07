# Gamma-sum asymptotic for Langmuir birth–death weights

A rescaled finite sum of rising-factorial weights against geometric decay converges to the scaled lower incomplete gamma integral whenever the upper-index shift vanishes faster than $1/\log N$.

**Setting.** Let $\alpha > 0$ and $\beta > 0$ be real numbers. Fix an integer $N_0 \ge 1$, let $(\alpha_N)_{N \ge N_0}$ be a non-increasing real sequence converging to $\alpha$ ($\alpha_N \ge \alpha$ for all $N \ge N_0$ and $\alpha_N \to \alpha$) such that $(\alpha_N - \alpha)\log N \to 0$ as $N \to \infty$, and let $(\beta_N)_{N \ge N_0}$ be a real sequence with $\beta_N \to \beta$ as $N \to \infty$.

**Lemma.** As $N \to \infty$,

$$
N^{-\alpha_N} \sum_{k=0}^N \frac{\Gamma(\alpha_N + k)}{k!} \left(1 - \frac{\beta_N}{N}\right)^k \longrightarrow \int_0^1 x^{\alpha - 1} e^{-\beta x}\,dx = \beta^{-\alpha}\,\Gamma(\alpha, \beta),
$$

where $\Gamma(z)$ is the Euler gamma function and $\Gamma(\alpha, \beta) = \int_0^\beta s^{\alpha - 1} e^{-s}\,ds$ is the lower incomplete gamma function.

## Depends on

None.

## Proof depends on

None.

## Remarks

The two-argument symbol $\Gamma(\alpha, \beta)$ denotes the lower incomplete gamma integral $\int_0^\beta s^{\alpha - 1} e^{-s}\,ds$, matching the source's notation. Allowing the sequences to be defined from some $N_0 \ge 1$ onward accommodates applications such as $a_N = c_1 N/(c_3 N - c_1)$ (defined and non-increasing for $N > c_1/c_3$); the source states Lemma 2 as $N \to \infty$ without fixing a starting index.

## Expansion

For every $N \ge N_0$, $\alpha_N \ge \alpha > 0$ ensures $\alpha_N + k > 0$ for all $k \ge 0$, and $\beta_N \to \beta > 0$ ensures $1 - \beta_N / N \in (0, 1)$ for all sufficiently large $N$. For fixed $\alpha_N \equiv \alpha$, splitting the sum at $k(N) = \lfloor \delta \log N \rfloor$ with $0 < \delta < \alpha$ makes the initial segment vanish as $O(N^{\delta - \alpha})$, while on $k > k(N)$ the Gauss asymptotic $\Gamma(\alpha + k)/(k!\,k^{\alpha - 1}) \to 1$ reduces the tail to a Riemann sum for $\beta^{-\alpha}\Gamma(\alpha, \beta)$. For non-increasing $\alpha_N \downarrow \alpha$, the hypothesis $(\alpha_N - \alpha)\log N \to 0$ implies $N^{\alpha_N - \alpha} \to 1$ and (for $k \ge N_0$) $\prod_{s=0}^k (\alpha_k + s)/(\alpha + s) \to 1$, sandwiching the tail $k(N) \le k \le N$ between the constant-$\alpha$ lower bound and the $\alpha_k$ upper bound since $\alpha \le \alpha_N \le \alpha_k$.

## Sources

- Grzegorz A. Rempala and Iwona Pawlikowska, "Limit theorems for hybridization reactions on oligonucleotide microarrays", *Journal of Multivariate Analysis* 99(9) (2008), 2082–2095, <https://doi.org/10.1016/j.jmva.2008.02.014>; section and lemma locators verified in the authors' manuscript arXiv:0802.1192v1 (2008), Section 3 (Lemma 2), <https://doi.org/10.48550/arXiv.0802.1192>.
