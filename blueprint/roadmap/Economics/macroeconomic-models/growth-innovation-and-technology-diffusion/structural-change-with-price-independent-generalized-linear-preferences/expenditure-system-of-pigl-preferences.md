# Expenditure system of price-independent generalized linear preferences

Let $0 < \varepsilon \le \gamma < 1$ and $\nu > 0$. For prices $P_G, P_S > 0$ of goods and services and expenditure $e > 0$, the indirect utility is

$$V(P_G, P_S, e) = \frac{1}{\varepsilon}\Bigl[\frac{e}{P_S}\Bigr]^\varepsilon - \frac{\nu}{\gamma}\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma - \frac1\varepsilon + \frac\nu\gamma .$$

The source also covers $\varepsilon = 0$ and $\gamma = 0$ as limiting cases. Write $\eta_G = \nu(P_S/e)^\varepsilon(P_G/P_S)^\gamma$ and $\eta_S = 1 - \eta_G$.

1. *Demands.* By Roy's identity, the Marshallian demands are

    $$x_G = \nu\frac{e}{P_G}\Bigl[\frac{P_S}{e}\Bigr]^\varepsilon\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma,\qquad x_S = \frac{e}{P_S}\Bigl\{1 - \nu\Bigl[\frac{P_S}{e}\Bigr]^\varepsilon\Bigl[\frac{P_G}{P_S}\Bigr]^\gamma\Bigr\}.$$

    So the expenditure shares are $P_Gx_G/e = \eta_G$ and $P_Sx_S/e = \eta_S$.

2. *Expenditure elasticities.* The expenditure elasticity of $x_G$ is $1 - \varepsilon \in (0, 1)$. If $\eta_S > 0$, that of $x_S$ is larger than $1$.
3. *Elasticity of substitution.* The source's elasticity of substitution between goods and services,

    $$\sigma = 1 - \gamma - \frac{\eta_G}{1 - \eta_G}(\gamma - \varepsilon),$$

    is at most $1$ whenever $0 < \eta_G < 1$.

*Proof.*

*Part 1.* $V_e = e^{\varepsilon-1}P_S^{-\varepsilon} > 0$, $V_{P_G} = -\nu P_G^{\gamma-1}P_S^{-\gamma}$ and

$$V_{P_S} = -e^\varepsilon P_S^{-\varepsilon-1} + \nu P_G^\gamma P_S^{-\gamma-1} .$$

Roy's identity $x_j = -V_{P_j}/V_e$ gives the
two formulas, after collecting powers of $e$, $P_G$ and $P_S$. Multiplying by $P_j/e$ gives the shares.

*Part 2.* $\ln x_G = \ln\nu + (1 - \varepsilon)\ln e + (\text{terms in prices})$, so the elasticity is $1 - \varepsilon$. For services, $x_S = e\eta_S/P_S$, and $\eta_G$ has expenditure elasticity
$-\varepsilon$. So $d\ln\eta_S/d\ln e = \varepsilon\eta_G/\eta_S$, and the elasticity of $x_S$ is $1 + \varepsilon\eta_G/\eta_S$, which exceeds $1$ when $\varepsilon > 0$ and $\eta_G, \eta_S > 0$.

*Part 3.* $\gamma \ge 0$, $\gamma - \varepsilon \ge 0$ and $\eta_G/(1 - \eta_G) > 0$, so each subtracted term is nonnegative. $\square$

The source states parts 1–2 as its Lemma 3(i)–(ii) and the shares as equation (20). It states the formula in part 3 as Lemma 3(iii), and its derivation is
held here. Its Lemma 1 is also held: $V$ is a valid indirect utility function if and only if

$$e^\varepsilon \ge \frac{1-\varepsilon}{1-\gamma}\nu P_G^\gamma P_S^{\varepsilon-\gamma},$$

equivalently $\eta_G \le (1-\gamma)/(1-\varepsilon)$. Its proof is in the Supplemental Material, which is not banked. The proofs here are this page's own.

## Depends on

- [Roy's identity](../../../consumer-theory/duality-of-expenditure-and-indirect-utility/roy-s-identity.md)

## Proof depends on

None.

## Sources

- T. Boppart, "Structural change and the Kaldor facts in a growth model with relative price effects and non-Gorman preferences", *Econometrica* 82(6):2167–2196, 2014, <https://doi.org/10.3982/ECTA11354>, Section 3.1, equations (2)–(3) and Lemma 1, and Section 3.5.2, Lemma 3 and equation (20) (printed pp.2174–2179).
