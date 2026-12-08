# Finite-sample validity of circular-shift and trial-permutation surrogate tests

Because filtered neural time series are temporally autocorrelated, asymptotic i.i.d. null formulas can misstate significance; circular-shift or trial-shuffle surrogate tests achieve exact finite-sample Type-I error control under group exchangeability.

**Theorem (Randomization / surrogate validity).** Let $G$ be a finite group acting measurably on a sample space $\mathcal{X}$ (for example, the cyclic shift group $\mathbb{Z}_T$ shifting the amplitude time series $A_H$ cyclically relative to $\phi_L$, or the symmetric group $S_N$ permuting trial labels between two channels), let $S : \mathcal{X} \to \mathbb{R}$ be a real-valued coupling statistic (such as PLV, MVL, or Tort MI), and suppose the null law of $X \in \mathcal{X}$ is $G$-invariant ($g \cdot X \stackrel{d}{=} X$ for every $g \in G$). Draw $M \ge 1$ i.i.d. uniform elements $g_1, \dots, g_M \in G$ independent of $X$, set $T_0 = S(X)$ and $T_m = S(g_m \cdot X)$ ($m = 1, \dots, M$), and define the empirical Monte Carlo $p$-value

$$
\hat{p} = \frac{1 + \sum_{m=1}^M \mathbf{1}\{T_m \ge T_0\}}{M + 1}.
$$

Then for every significance level $\alpha \in [0, 1]$,

$$
\mathbb{P}(\hat{p} \le \alpha) \le \frac{\lfloor (M + 1)\alpha \rfloor}{M + 1} \le \alpha.
$$

**Proof sketch.** Let $g_0 \sim \operatorname{Uniform}(G)$ independently of $(X, g_1, \dots, g_M)$ and replace $X$ by $g_0 \cdot X$ (which preserves the joint law by $G$-invariance) and $g_m$ by $g_m g_0^{-1}$ (which leaves $(g_0, g_1, \dots, g_M)$ i.i.d. uniform on $G$). Thus $(T_0, T_1, \dots, T_M)$ is exchangeable. Conditioning on the multiset $\{T_0, T_1, \dots, T_M\}$, the rank $R = 1 + \sum_{m=1}^M \mathbf{1}\{T_m \ge T_0\}$ satisfies $\mathbb{P}(R \le k) \le k / (M + 1)$ for every integer $k \in \{0, \dots, M + 1\}$, with equality whenever there are no ties. Taking $k = \lfloor (M + 1)\alpha \rfloor$ yields $\mathbb{P}(\hat{p} \le \alpha) \le \alpha$.

## Depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)

## Proof depends on

- [Phase-locking value (PLV) and debiased pairwise phase consistency (PPC)](phase-locking-value.md)
- [Phase-amplitude coupling: mean vector length and Tort modulation index](phase-amplitude-coupling-modulation-index.md)

## Sources

- E. L. Lehmann and J. P. Romano, *Testing Statistical Hypotheses*, 3rd ed., Springer, 2005, Section 15.2, Theorem 15.2.1, [doi:10.1007/0-387-27605-X](https://doi.org/10.1007/0-387-27605-X).
- B. Phipson and G. K. Smyth, "Permutation P-values should never be zero: calculating exact P-values when permutations are randomly drawn", *Statistical Applications in Genetics and Molecular Biology* 9(1) (2010), Article 39, Section 2, Equation (1), [doi:10.2202/1544-6115.1585](https://doi.org/10.2202/1544-6115.1585).
- R. T. Canolty et al., "High gamma power is phase-locked to theta oscillations in human neocortex", *Science* 313(5793) (2006), 1626–1628, Supporting Online Material (time-shift surrogate construction), [doi:10.1126/science.1128115](https://doi.org/10.1126/science.1128115).
