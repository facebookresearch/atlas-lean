# Slopes of extraction paths in the resource–stock plane

Take the simplified production function $F(K, R, S) = iK + \varphi(R) + \psi(S)$, with a constant interest rate $i > 0$, $\varphi' > 0 > \varphi''$ and $\psi' > 0$. Let $P(R) = \varphi'(R)$ be the inverse demand for carbon, with $P' < 0$ and price elasticity $\varepsilon(R) = -P(R)/\big(RP'(R)\big) > 0$. Let $g(S)$ be the unit extraction cost. Consider a differentiable extraction path with $R(t) > 0$ and $\dot S = -R$, and write $dR/dS = \dot R/\dot S$ for the slope of the path $t \mapsto (S(t), R(t))$ in the $(S, R)$ plane.

**Theorem.** Along such a path:

1. if the consumer price satisfies $\rho_{\rm eff} = \dot P/\big(P - g(S)\big)$ for a constant effective discount rate $\rho_{\rm eff}$, then

    $$
    \frac{dR}{dS} = \varepsilon(R)\,\rho_{\rm eff}\Big(1 - \frac{g(S)}{P(R)}\Big);
    $$

2. if it satisfies the efficiency condition $i\big(P - g(S)\big) = \dot P + \psi'(S)$, then

    $$
    \frac{dR}{dS} = \varepsilon(R)\Big[i\Big(1 - \frac{g(S)}{P(R)}\Big) - \frac{\psi'(S)}{P(R)}\Big];
    $$

3. at any point $(S, R)$ with $P(R) > g(S)$, the slope in part 1 is strictly increasing in $\rho_{\rm eff}$, and the efficient slope of part 2 is strictly smaller than the slope of part 1 with $\rho_{\rm eff} = i$. Hence, for $\pi > 0$, the slope with $\rho_{\rm eff} = i + \pi$ (insecure property rights) is larger than with $\rho_{\rm eff} = i$. A falling cash flow tax factor ($\hat\theta^\ast < 0$, $\rho_{\rm eff} = i + \pi - \hat\theta^\ast$) gives a larger slope still.

**Proof.** Since $P(t) = P(R(t))$, $\dot P/P = P'(R)\dot R/P = -\dot R/(\varepsilon R)$, so $dR/dS = -\dot R/R = \varepsilon\,\dot P/P$. Under part 1's condition, $\dot P/P = \rho_{\rm eff}(1 - g/P)$. Under part 2's, $\dot P/P = i(1 - g/P) - \psi'/P$. Part 3 follows because $\varepsilon > 0$, $1 - g/P > 0$ and $\psi'/P > 0$, and the slope in part 1 increases in $\rho_{\rm eff}$.

Part 1 with $\rho_{\rm eff} = i + \pi$ is the source's (11), and with $\rho_{\rm eff} = i + \pi - \hat\theta^\ast$ it is (19). Part 2 is (12). The market conditions are those of [the arbitrage conditions under resource taxes](hotelling-arbitrage-conditions-under-resource-taxes.md), and the efficiency condition is that of [the efficiency conditions for extraction with a greenhouse stock effect](efficiency-conditions-for-extraction-with-a-greenhouse-stock-effect.md) with $f_K = i$, $f_R = P$ and $f_S = \psi'$. The theorem compares slopes at a point. The source's further statements are held, not claimed here: that the paths through the initial stock are ordered as a whole, and that every path satisfying the necessary conditions and transversality reaches the origin (its Appendix).

## Depends on

- [Hotelling arbitrage conditions under resource taxes](hotelling-arbitrage-conditions-under-resource-taxes.md)
- [Efficiency conditions for extraction with a greenhouse stock effect](efficiency-conditions-for-extraction-with-a-greenhouse-stock-effect.md)

## Proof depends on

None beyond the pages linked under Depends on.

## Sources

- H.-W. Sinn, "Public policies against global warming: a supply side approach", *International Tax and Public Finance* 15(4):360–394, 2008, <https://doi.org/10.1007/s10797-008-9082-z>; published version: Section 4, equations (10)–(12) and Fig. 1, printed pp. 374–376; Section 5, equation (19), printed p. 380.
