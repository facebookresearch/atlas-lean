# Ganguli–Simoncelli optimal neural resource allocation from stimulus priors

Allocating a finite population of homogeneously shaped tuning curves to optimize Fisher-information-based coding objectives concentrates neurons densely with narrower tuning widths in high-probability stimulus regions as an exact power of the stimulus prior.

**Theorem.** Let $p : I \to (0, \infty)$ be a continuous probability density of a scalar stimulus $s$ on an interval $I \subseteq \mathbb{R}$. Consider a warped homogeneous Poisson population characterized by a continuous local cell density $d : I \to (0, \infty)$ and continuous response gain $g : I \to (0, \infty)$ subject to the total neuron budget $\int_I d(s)\, ds = N > 0$ and expected metabolic spike-rate budget $\int_I p(s) g(s)\, ds = R > 0$, with local Fisher information $I_F(s) = c\, g(s)\, d(s)^2$ ($c > 0$).

1. *Infomax objective:* Assume additionally that $\int_I p(s)|\ln p(s)|\,ds < \infty$. Maximizing the asymptotic mutual-information lower bound $J_{\mathrm{info}}(d, g) = \int_I p(s) \ln\sqrt{I_F(s)}\, ds$ subject to both budgets has the unique maximizer

    $$
    d_{\mathrm{info}}^*(s) = N\, p(s), \qquad g_{\mathrm{info}}^*(s) = R,
    $$

    allocating uniform firing gain and cell density proportional to $p(s)$.

2. *Joint $L_\beta$ Cramér–Rao loss:* For any $\beta > 0$ such that $\int_I p(s)^{(\beta + 1)/(3\beta + 1)}\, ds < \infty$, minimizing $L_\beta(d, g) = \int_I p(s)\, I_F(s)^{-\beta}\, ds$ subject to both budgets has the unique minimizer

    $$
    d_\beta^*(s) \propto p(s)^{\frac{\beta + 1}{3\beta + 1}}, \qquad g_\beta^*(s) \propto p(s)^{-\frac{2\beta}{3\beta + 1}},
    $$

    normalized to $\int_I d_\beta^* = N$ and $\int_I p\, g_\beta^* = R$. In particular, expected Cramér–Rao MSE ($\beta = 1$) yields $d^*(s) \propto p(s)^{1/2}$ and $g^*(s) \propto p(s)^{-1/2}$.

**Derivation.** For part 1, $J_{\mathrm{info}}$ splits additively into $\frac{1}{2}\int_I p\ln g + \int_I p\ln d + \frac{1}{2}\ln c$; Jensen's inequality gives $\int_I p\ln g \le \ln R$ with equality iff $g \equiv R$, and Gibbs' inequality gives $-D_{\mathrm{KL}}(p \,\|\, d/N) \le 0$ with equality iff $d = N p$. For part 2, set $f_1 = p g^{-\beta} d^{-2\beta}$, $f_2 = p g$, and $f_3 = d$, with reciprocal exponents $(1/q_1, 1/q_2, 1/q_3) = (1, \beta, 2\beta) / (1 + 3\beta)$ summing to $1$. Because $f_1^{1/q_1} f_2^{1/q_2} f_3^{1/q_3} = p^{(\beta+1)/(3\beta+1)}$, three-term Hölder's inequality gives

$$
\int_I p(s)^{\frac{\beta+1}{3\beta+1}}\, ds \le \Bigl(\int_I f_1\Bigr)^{1/q_1} \Bigl(\int_I f_2\Bigr)^{1/q_2} \Bigl(\int_I f_3\Bigr)^{1/q_3},
$$

with equality iff $f_1 \propto f_2 \propto f_3$, which solves uniquely to $d \propto p^{(\beta+1)/(3\beta+1)}$ and $g \propto p^{-2\beta/(3\beta+1)}$.

## Depends on

- [Fisher information of an independent Poisson neural population](../population-coding-and-fisher-information/independent-poisson-population-fisher-information.md)

## Proof depends on

- [Fisher information of an independent Poisson neural population](../population-coding-and-fisher-information/independent-poisson-population-fisher-information.md)

## Sources

- D. Ganguli and E. P. Simoncelli, "Efficient sensory encoding and Bayesian inference with heterogeneous neural populations," *Neural Computation* 26(10) (2014), 2103–2134, §2 & §4.1 (Table 1). <https://doi.org/10.1162/NECO_a_00638>
