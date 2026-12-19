# Sensitive-resistant model with drug-induced resistance

Let $S(t), R(t) \ge 0$ be the sensitive and resistant tumour fractions, nondimensionalized so that the carrying capacity is $1$ and the sensitive growth rate is $1$. Let $u : [0,\infty) \to [0, u_{\max}]$ be a bounded measurable [drug dose](../is-dose.md). With spontaneous resistance rate $\epsilon > 0$, induction rate $\alpha \ge 0$, cytotoxicity $d \ge 0$ against sensitive cells and relative resistant growth rate $p_r > 0$, consider

$$
\begin{aligned}
\dot S &= \big(1 - (S + R)\big) S - \big(\epsilon + \alpha u(t)\big) S - d\, u(t)\, S,\\
\dot R &= p_r\big(1 - (S + R)\big) R + \big(\epsilon + \alpha u(t)\big) S .
\end{aligned}
$$

Resistance thus arises spontaneously at rate $\epsilon$ and is induced by the drug at rate $\alpha u(t)$; $\alpha = 0$ is the purely selective (Luria–Delbrück) case.

**Theorem (well-posedness and invariance).** For every such $u$ and initial condition in the [triangle](../triangle.md) $\mathcal{T} = \{(S,R) : S, R \ge 0,\ S + R \le 1\}$, there is a [solution](../is-solution-2.md) defined for all $t \ge 0$, any two solutions agree for $t \ge 0$, and $\mathcal{T}$ is forward invariant.

**Theorem (eventual resistance).** For every such $u$ and initial condition in $\mathcal{T} \setminus \{(0,0)\}$, $(S(t), R(t)) \to (0, 1)$ as $t \to \infty$. The origin $(0,0)$ is an equilibrium for every $u$.

**Identifiability.** Suppose $d > 0$. For a purely sensitive initial tumour, $S(0) = S_0 \in (0, 1)$ and $R(0) = 0$, the [observations](../observations.md) are the eight values at $t = 0$: $V(0)$ and $V'(0)$ under $u \equiv 0$, $V'(0)$ under $u \equiv 1$, $V''(0)$ under $u \equiv 0, 1, 2$, and $V'''(0)$ under $u \equiv 0$ and under $u(t) = t$, where $V = S + R$ (the source's Eq. (A13)). If two [admissible parameter](../admissible-2.md) sets with initial fractions $S_0, S_0' \in (0, 1)$ give the same observations, then the parameters $\epsilon$, $\alpha$, $d$, $p_r$ and the initial fractions agree (structural identifiability).

## Sources

- J. M. Greene, J. L. Gevertz, E. D. Sontag, "Mathematical approach to differentiate spontaneous and induced evolution to drug resistance during cancer treatment", JCO Clinical Cancer Informatics 3 (2019) 1–20, Eqs. (1)–(5), Appendix Eqs. (A1)–(A3), Theorems 1–2, and the structural identifiability appendix (Eqs. (A13)–(A17)), <https://doi.org/10.1200/cci.18.00087>, PMCID PMC6873992. The source's identifiability analysis takes $p_r < 1$; the statement above does not need it.
