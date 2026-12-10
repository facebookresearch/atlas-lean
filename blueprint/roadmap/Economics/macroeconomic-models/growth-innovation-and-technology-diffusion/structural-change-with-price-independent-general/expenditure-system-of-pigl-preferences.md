# Expenditure system of price-independent generalized linear preferences

Let $0 < \varepsilon \le \gamma < 1$ and $\nu > 0$. For prices $P_G, P_S > 0$ of goods and services and expenditure $e > 0$ with $e^\varepsilon \ge \frac{1-\varepsilon}{1-\gamma}\nu P_G^\gamma P_S^{\varepsilon-\gamma}$ (the source's Lemma 1 condition under which the function $V$ below is a valid indirect utility function), the indirect utility is

$$V(P_G, P_S, e) = \frac{1}{\varepsilon}\Bigl[\frac{e}{P_S}\Bigr]^\varepsilon - \frac{\nu}{\gamma}\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma - \frac1\varepsilon + \frac\nu\gamma .$$

The source also covers $\varepsilon = 0$ and $\gamma = 0$ as limiting cases. Write $\eta_G = \nu(P_S/e)^\varepsilon(P_G/P_S)^\gamma$ and $\eta_S = 1 - \eta_G$.

1. *Demands.* By Roy's identity, the Marshallian demands are

    $$x_G = \nu\frac{e}{P_G}\Bigl[\frac{P_S}{e}\Bigr]^\varepsilon\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma,\qquad x_S = \frac{e}{P_S}\Bigl\{1 - \nu\Bigl[\frac{P_S}{e}\Bigr]^\varepsilon\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma\Bigr\}.$$

    So the expenditure shares are $P_Gx_G/e = \eta_G$ and $P_Sx_S/e = \eta_S$.

2. *Expenditure elasticities.* The expenditure elasticity of $x_G$ is $1 - \varepsilon \in (0, 1)$. If $\eta_S > 0$, that of $x_S$ is larger than $1$.
3. *Elasticity of substitution.* The source's elasticity of substitution between goods and services,

    $$\sigma = 1 - \gamma - \frac{\eta_G}{1 - \eta_G}(\gamma - \varepsilon),$$

    is at most $1$ whenever $0 < \eta_G < 1$.

The source states parts 1–2 as its Lemma 3(i)–(ii), the shares as its equation (20) and the formula in part 3 as its Lemma 3(iii). Its Lemma 1 states that $V$ is a valid indirect utility function if and only if $e^\varepsilon \ge \frac{1-\varepsilon}{1-\gamma}\nu P_G^\gamma P_S^{\varepsilon-\gamma}$; its proofs of Lemmas 1 and 3 are in the source's Supplemental Material, Appendix B.1.

## Depends on

- [Roy's identity](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/roy-s-identity.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3.1, equations (2)–(3) and Lemma 1, and Section 3.5.2, Lemma 3 and equation (20) (printed pp.2174–2179).
