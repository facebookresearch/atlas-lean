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
- [The pointwise Coleman update is well defined](coleman-update-well-defined.md)
- [Assets decline at high wealth uniformly on compact price sets](uniform-asset-drift-on-price-compacts.md)
- [Uniform access to the borrowing constraint on a bounded asset interval](borrowing-constraint-uniform-access.md)
- [Asset supply bound at a negative interest rate](negative-rate-asset-supply-bound.md)

## Expansion

- **Coleman policy iteration.** Beyond pointwise well-definedness, prove that the update preserves the marginal-utility class and is a contraction in the complete uniform metric. Show that its fixed point gives the unique optimal consumption policy by verifying transversality and Euler sufficiency without assuming bounded period utility.
- **Invariant wealth law and weak continuity.** Prove that optimal saving strictly reduces positive assets in the lowest productivity state and sets next-period assets to zero for sufficiently small current holdings in that state. Use monotonicity and the large-asset drift bound to obtain invariant intervals containing any prescribed bounded set of initial assets. Apply the uniform access estimate to prove positive-probability finite-time access from every finite starting asset level, and establish existence and uniqueness of the invariant law. Prove price continuity of the policy and weak continuity of $\mu_{r,w(r)}$ along the factor-price frontier. Use a common compact support on compact price intervals to obtain continuity of $EA(r,w(r))$.
- **Boundary comparisons and market clearing.** At the upper endpoint, prove that stationary mass on every bounded asset interval tends to zero as $r\uparrow 1/\beta-1$, deduce $EA(r,w(r))\to+\infty$, and show $K(r)\to K_{\mathrm{CM}}<\infty$. At the lower endpoint, show $K(r)\to+\infty$ as $r\downarrow-\delta$ under the stated Inada conditions. The negative-rate asset-supply bound is pointwise in the wage and does not establish bounded asset supply at this endpoint. Instead, prove $w(r)/K(r)\to0$ and use the bound to show that asset supply is negligible relative to capital demand. Combine the two signs with continuity on a compact subinterval to obtain a market-clearing root in $(-\delta,1/\beta-1)$. The one-sided divergence below the upper endpoint does not itself rule out equilibria at or above that endpoint; the claim about every equilibrium needs that exclusion for the stated Markov model.

## Sources

- Ömer T. Açıkgöz, "On the existence and uniqueness of stationary equilibrium in Bewley economies with production", *Journal of Economic Theory* 173:18–55, 2018, [doi:10.1016/j.jet.2017.10.006](https://doi.org/10.1016/j.jet.2017.10.006), Theorem 1 (Section 3, existence of stationary recursive competitive equilibrium).
- S. Rao Aiyagari, "Uninsured Idiosyncratic Risk and Aggregate Saving", *The Quarterly Journal of Economics* 109(3):659–684, 1994, [doi:10.2307/2118417](https://doi.org/10.2307/2118417), Section II (pp. 661–669, model formulation and economic characterization).
