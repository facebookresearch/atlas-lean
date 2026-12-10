# Aiyagari heterogeneous-agent production stationary equilibrium

In Aiyagari's heterogeneous-agent production economy with uninsured discrete Markov labor shocks, there exists a stationary general equilibrium whose interest rate lies strictly below $1/\beta - 1$ and whose aggregate capital exceeds the complete-markets Ramsey level.

Combine a continuum of households solving the [income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md) (normalized aggregate labor $N = 1$, no-borrowing limit $\underline{a} = 0$, finite irreducible aperiodic Markov productivity with positive persistence in the lowest state $\Pi(s_{\min}, s_{\min}) > 0$) with a neoclassical production function $f(K)$ as in the [Ramsey–Cass–Koopmans economy](../ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md) ($\delta \in (0, 1)$). An **Aiyagari stationary equilibrium** is a tuple $(K^*, r^*, w^*, \mu^*)$ with $K^* > 0$, $r^* = f'(K^*) - \delta$, $w^* = f(K^*) - K^* f'(K^*)$, and a [stationary wealth distribution](stationary-cross-sectional-wealth-distribution.md) $\mu^*$ at prices $(r^*, w^*)$ such that the capital market clears:

$$
EA(r^*, w^*) = K^*.
$$

**Theorem (Aiyagari 1994; Açıkgöz 2018, Theorem 1).** Under neoclassical Inada conditions on $f$ with $\delta \in (0, 1)$, CRRA utility $u(c) = c^{1-\sigma}/(1-\sigma)$ ($\sigma > 0$, or $\log c$), no-borrowing limit $\underline{a} = 0$, and non-degenerate irreducible aperiodic discrete Markov labor shocks with $\Pi(s_{\min}, s_{\min}) > 0$, there exists a stationary equilibrium $(K^*, r^*, w^*, \mu^*)$. Moreover, every stationary equilibrium satisfies

$$
r^* < \frac{1}{\beta} - 1, \qquad K^* > K_{\mathrm{CM}},
$$

where $K_{\mathrm{CM}}$ is the complete-markets modified golden-rule capital stock solving $f'(K_{\mathrm{CM}}) - \delta = 1/\beta - 1$.

## Depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)
- [Ramsey–Cass–Koopmans neoclassical optimal growth model](../ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md)
- [Ramsey Euler equation and the modified golden rule](../ramsey-cass-koopmans-growth/ramsey-euler-equation-and-modified-golden-rule.md)

## Proof depends on

- [Bewley–Huggett–Aiyagari income-fluctuation problem](bewley-huggett-aiyagari-household-problem.md)
- [Stationary cross-sectional wealth distribution and aggregate asset supply](stationary-cross-sectional-wealth-distribution.md)
- [Precautionary saving and unbounded asset accumulation when β(1 + r) ≥ 1](precautionary-saving-and-asset-divergence-at-beta-r-one.md)
- [Ramsey–Cass–Koopmans neoclassical optimal growth model](../ramsey-cass-koopmans-growth/ramsey-cass-koopmans-economy.md)
- [Ramsey Euler equation and the modified golden rule](../ramsey-cass-koopmans-growth/ramsey-euler-equation-and-modified-golden-rule.md)

## Expansion

Decomposing Açıkgöz's existence proof into self-contained steps requires:

- **Coleman policy-operator existence:** constructing the unique optimal consumption policy for unbounded CRRA utility via Euler-equation policy iteration without assuming bounded period utility.
- **Unique invariant wealth measure and weak continuity:** proving that every agent hits the borrowing constraint in finite time with positive probability under $\Pi(s_{\min}, s_{\min}) > 0$, giving a unique invariant measure $\mu_{r, w(r)}$ varying weakly continuously along the factor-price frontier $w(r) = f(K(r)) - K(r) f'(K(r))$.
- **Boundary limits of asset supply vs. capital demand:** proving $EA(r, w(r)) \to +\infty$ as $r \uparrow 1/\beta - 1$ while $K(r) \to K_{\mathrm{CM}} < \infty$, and $K(r) \to +\infty$ as $r \downarrow -\delta$ while $EA(r, w(r))$ remains bounded, yielding a market-clearing root on $(-\delta, 1/\beta - 1)$.

## Sources

- Ömer T. Açıkgöz, "On the existence and uniqueness of stationary equilibrium in Bewley economies with production", *Journal of Economic Theory* 173:18–55, 2018, [doi:10.1016/j.jet.2017.10.006](https://doi.org/10.1016/j.jet.2017.10.006), Theorem 1 (Section 3, existence of stationary recursive competitive equilibrium).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II (pp. 661–669, model formulation and economic characterization).
